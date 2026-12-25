#!/usr/bin/env python3
"""
Automated Verification & Audit Script for charp-radial-projections-abc.

Checks:
  1. Lean 4.36.0 hygiene: zero banned tokens (sorry, admit, native_decide, custom axiom,
     unsafe, implemented_by, partial, opaque, extern), portable lakefile.toml / lake-manifest.json,
     and (unless --static-only) live `lake build` + live `#print axioms` audit strictly within
     {propext, Classical.choice, Quot.sound}.
  2. LaTeX audit on paper/main.tex: pure-ASCII pdfLaTeX safety (ord(c) <= 127), balanced braces
     and environments, and 100% \\label/\\ref/\\cite/\\bibitem closure (0 missing refs, 0 missing cites,
     0 uncited bibitems).
  3. Markdown hygiene: zero accidental bare half-width tilde `~` strikethroughs outside code blocks
     and inline code spans across README.md and paper/*.md.
  4. Privacy & workspace hygiene: zero leaked host paths or personal usernames across publishable files.
"""

import argparse
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*(?:private\s+|protected\s+)?axiom\b", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"implemented_by", "implemented_by"),
    (r"^\s*(?:private\s+|protected\s+)?partial\b", "partial"),
    (r"^\s*(?:private\s+|protected\s+)?opaque\b", "opaque"),
    (r"@\[extern", "@[extern]"),
]

PRIVACY_PATTERNS = [
    r"[A-Za-z]:\\Users\\",
    r"[A-Za-z]:/Users/",
    r"/home/[a-zA-Z0-9_-]+/",
    r"f:\\AntiGravity",
    r"f:/AntiGravity",
]


def strip_lean_comments_and_strings(text: str) -> str:
    # Remove block comments /- ... -/ (non-nested approximation + line comments -- ...)
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    lines = []
    for line in text.splitlines():
        line = re.sub(r"--.*$", "", line)
        lines.append(line)
    return "\n".join(lines)


def audit_lean_static():
    errors = []
    lean_files = sorted(
        list((LEAN_DIR / "CharpRadialABC").glob("*.lean")) + [LEAN_DIR / "CharpRadialABC.lean"]
    )
    if not lean_files:
        return ["No Lean source files found."], {}

    line_counts = {}
    for lf in lean_files:
        if not lf.exists():
            errors.append(f"Missing expected Lean file: {lf.relative_to(ROOT)}")
            continue
        raw = lf.read_text(encoding="utf-8")
        line_counts[str(lf.relative_to(ROOT)).replace("\\", "/")] = len(raw.splitlines())
        cleaned = strip_lean_comments_and_strings(raw)
        for pat, label in BANNED_LEAN_PATTERNS:
            for m in re.finditer(pat, cleaned, flags=re.MULTILINE):
                line_no = cleaned[: m.start()].count("\n") + 1
                errors.append(f"Banned token '{label}' in {lf.relative_to(ROOT)}:{line_no}")

    # Check lakefile.toml and lake-manifest.json for local paths
    for cfg in [LEAN_DIR / "lakefile.toml", LEAN_DIR / "lake-manifest.json"]:
        if not cfg.exists():
            errors.append(f"Missing {cfg.relative_to(ROOT)}")
            continue
        txt = cfg.read_text(encoding="utf-8")
        if "file://" in txt or re.search(r"[A-Za-z]:\\", txt) or re.search(r'"packagesDir"\s*:\s*"(?!\.lake/packages")', txt) or (cfg.name == "lakefile.toml" and "packagesDir" in txt):
            errors.append(f"Non-portable local path reference in {cfg.relative_to(ROOT)}")
        if cfg.name == "lakefile.toml":
            if "autoImplicit = false" not in txt or "relaxedAutoImplicit = false" not in txt:
                errors.append("lakefile.toml missing autoImplicit=false or relaxedAutoImplicit=false")

    return errors, line_counts


def audit_lean_live():
    errors = []
    print("  [Live] Running `lake build` in lean/ ...")
    res_build = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res_build.returncode != 0:
        errors.append(f"`lake build` failed (exit {res_build.returncode}):\n{res_build.stdout}\n{res_build.stderr}")
        return errors, 0

    print("  [Live] Running `lake env lean CharpRadialABC.lean` for #print axioms audit ...")
    res_ax = subprocess.run(
        ["lake", "env", "lean", "CharpRadialABC.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res_ax.returncode != 0:
        errors.append(f"`lake env lean CharpRadialABC.lean` failed (exit {res_ax.returncode}):\n{res_ax.stdout}\n{res_ax.stderr}")
        return errors, 0

    combined = res_ax.stdout + "\n" + res_ax.stderr
    if "warning:" in combined.lower():
        errors.append(f"Compiler warnings detected in CharpRadialABC.lean:\n{combined}")

    # Parse every `'Name' depends on axioms: [...]` (including multi-line wrapped lists)
    # or `'Name' does not depend on any axioms`
    expected_count = len(re.findall(r"^\s*#print\s+axioms\b", (LEAN_DIR / "CharpRadialABC.lean").read_text(encoding="utf-8"), flags=re.MULTILINE))
    ax_count = 0
    for m_dep in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", combined, flags=re.DOTALL):
        ax_count += 1
        thm = m_dep.group(1)
        axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
        extra = axs - ALLOWED_AXIOMS
        if extra:
            errors.append(f"Disallowed axioms for {thm}: {sorted(extra)}")
    for m_none in re.finditer(r"'([^']+)'\s+does not depend on any axioms", combined):
        ax_count += 1

    if ax_count == 0 or ax_count != expected_count:
        errors.append(f"Expected {expected_count} `#print axioms` outputs in CharpRadialABC.lean, parsed {ax_count}.")

    return errors, ax_count


def audit_latex():
    errors = []
    if not PAPER_TEX.exists():
        return [f"Missing {PAPER_TEX.relative_to(ROOT)}"]

    txt = PAPER_TEX.read_text(encoding="utf-8")
    # 1. Pure ASCII check
    non_ascii = [(i + 1, ch, hex(ord(ch))) for i, line in enumerate(txt.splitlines()) for ch in line if ord(ch) > 127]
    if non_ascii:
        errors.append(f"Non-ASCII characters in paper/main.tex (pdfLaTeX hazard): {non_ascii[:5]} (total {len(non_ascii)})")

    # 2. Balanced unescaped braces
    depth = 0
    for i, line in enumerate(txt.splitlines(), 1):
        # Strip LaTeX comments (unescaped %)
        s = re.sub(r"(?<!\\)%.*$", "", line)
        j = 0
        while j < len(s):
            if s[j] == "\\" and j + 1 < len(s):
                j += 2
                continue
            if s[j] == "{":
                depth += 1
            elif s[j] == "}":
                depth -= 1
                if depth < 0:
                    errors.append(f"Unmatched '}}' in paper/main.tex line {i}")
                    depth = 0
            j += 1
    if depth != 0:
        errors.append(f"Unbalanced '{{'/'}}' braces in paper/main.tex (net depth = {depth})")

    # 3. Balanced \begin{...} / \end{...}
    stack = []
    for i, line in enumerate(txt.splitlines(), 1):
        s = re.sub(r"(?<!\\)%.*$", "", line)
        for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", s):
            kind, env = m.group(1), m.group(2)
            if kind == "begin":
                stack.append((env, i))
            else:
                if not stack or stack[-1][0] != env:
                    errors.append(f"Mismatched \\end{{{env}}} at line {i} (stack top: {stack[-1] if stack else None})")
                else:
                    stack.pop()
    if stack:
        errors.append(f"Unclosed LaTeX environments: {stack}")

    # 4. 100% \label / \ref / \cite / \bibitem closure
    labels = set(re.findall(r"\\label\{([^}]+)\}", txt))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", txt))
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", txt))
    cites = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", txt):
        cites.update(k.strip() for k in grp.split(",") if k.strip())

    missing_refs = sorted(refs - labels)
    missing_cites = sorted(cites - bibs)
    uncited_bibs = sorted(bibs - cites)
    if missing_refs:
        errors.append(f"Missing \\label for \\ref: {missing_refs}")
    if missing_cites:
        errors.append(f"Missing \\bibitem for \\cite: {missing_cites}")
    if uncited_bibs:
        errors.append(f"Uncited \\bibitem entries: {uncited_bibs}")

    return errors


def audit_markdown_and_privacy():
    errors = []
    # Check Markdown files for bare half-width tilde `~` outside fenced code blocks and inline backticks
    md_files = [ROOT / "README.md"] + sorted((ROOT / "paper").glob("*.md"))
    for mf in md_files:
        if not mf.exists():
            continue
        in_fence = False
        for i, line in enumerate(mf.read_text(encoding="utf-8").splitlines(), 1):
            if line.strip().startswith("```"):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            # Remove inline code spans `...` and display/inline LaTeX math $...$
            stripped = re.sub(r"`[^`]*`", "", line)
            stripped = re.sub(r"\$\$[^$]*\$\$", "", stripped)
            stripped = re.sub(r"\$[^$]*\$", "", stripped)
            # Flag any unescaped half-width ~
            if re.search(r"(?<!\\)~", stripped):
                errors.append(f"Bare half-width '~' (strikethrough hazard) in {mf.relative_to(ROOT)}:{i}: {line.strip()[:80]}")

    # Privacy scan across all publishable text files (pruning .lake and .git)
    scan_exts = {".tex", ".md", ".lean", ".py", ".toml", ".json", ".yml", ".yaml"}
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = [d for d in dirnames if d not in (".lake", ".git", "__pycache__")]
        for fn in filenames:
            path = pathlib.Path(dirpath) / fn
            rel = str(path.relative_to(ROOT)).replace("\\", "/")
            if path.suffix.lower() not in scan_exts:
                continue
            if path.name == "verify_lean_audit.py":
                continue  # Contains regex patterns themselves
            txt = path.read_text(encoding="utf-8", errors="ignore")
            for pat in PRIVACY_PATTERNS:
                if re.search(pat, txt):
                    errors.append(f"Privacy/local-path leak matching '{pat}' in {rel}")

    return errors


def main():
    parser = argparse.ArgumentParser(description="Automated repository verification & audit.")
    parser.add_argument("--static-only", action="store_true", help="Skip live lake build and #print axioms.")
    args = parser.parse_args()

    print("=" * 76)
    print("AUTOMATED AUDIT: charp-radial-projections-abc")
    print("=" * 76)

    all_errors = []

    e_lean_s, line_counts = audit_lean_static()
    all_errors.extend(e_lean_s)
    total_lean_lines = sum(line_counts.values())
    print(f"[1/4] Lean static hygiene: {'PASS' if not e_lean_s else 'FAIL'} ({total_lean_lines} total lines across {len(line_counts)} files)")
    for k, v in line_counts.items():
        print(f"      - {k}: {v} lines")

    if not args.static_only:
        e_lean_l, ax_count = audit_lean_live()
        all_errors.extend(e_lean_l)
        print(f"[2/4] Lean live build & #print axioms: {'PASS' if not e_lean_l else 'FAIL'} ({ax_count} flagship theorems audited)")
    else:
        print("[2/4] Lean live build & #print axioms: SKIPPED (--static-only)")

    e_tex = audit_latex()
    all_errors.extend(e_tex)
    print(f"[3/4] LaTeX pure-ASCII, braces & ref/cite closure: {'PASS' if not e_tex else 'FAIL'}")

    e_md = audit_markdown_and_privacy()
    all_errors.extend(e_md)
    print(f"[4/4] Markdown tilde hygiene & privacy scrub: {'PASS' if not e_md else 'FAIL'}")

    print("=" * 76)
    if all_errors:
        print(f"AUDIT FAILED ({len(all_errors)} issue(s)):")
        for err in all_errors:
            print("  ERROR:", err)
        sys.exit(1)
    print("ALL AUDIT CHECKS PASSED (0 errors).")
    print("=" * 76)


if __name__ == "__main__":
    main()
