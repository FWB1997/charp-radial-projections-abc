module

public import CharpProjections.LocalSimilitudePruning

/-!
# Projective Subfield Obstructions and Three-Tier `F`-Subspace Classification

This module formalizes the geometric obstruction theorems for radial projections over
the truncated power series ring `TruncPoly F m = F[[t]]/(t^m)` and over finite field
extensions `K / E`:

1. **Section 1 — 1-Separated Radial Projections and `SL₃(O_K)` Equivariance**:
   - `projDir1Sep` and `radialProj1Sep`: canonical 1-separated radial direction in `ℙ¹(R_m)`.
   - `sl3TransT`, `sl3TransT_bijective`, and `sl3TransT_radial_equivariant`: the projective
     transformation `T(u, v) = (u (1 + t u)⁻¹, v (1 + t u)⁻¹)` and exact equivariance of
     `|radialProj1Sep|`.
2. **Section 2 — Projective Subfield Plane `T(O_F²)` and Outside-Point Rigidity**:
   - `subfieldSquare`, `projSubfieldPlane`, `projSubfieldPlane_card`,
     `projSubfieldPlane_radial_card_even`, `projSubfieldPlane_noncollinear_witness`,
     and `outside_point_radial_injective`.
3. **Section 3 — Three-Tier `F`-Subspace Classification & `M₂ × M₁` vs `M₂ × M₂` Contrast**:
   - `subspace_grassmann_fullness` and `module_m2m1_vs_m2m2_bounds`.
-/

@[expose] public section

open scoped BigOperators
open Finset CharpSumProduct CharpProjections

namespace CharpRadialABC.RadialObstructions

/-! ## Section 1: 1-Separated Radial Projections and `SL₃(O_K)` Equivariance -/

section UnitsAndNilpotence

variable {F : Type*} {m : ℕ}

/-- Multiplication of the constant terms in `TruncPoly F m`. -/
lemma mul_coeff_zero [CommRing F] (hm : 0 < m) (a b : TruncPoly F m) :
    (a * b).coeff ⟨0, hm⟩ = a.coeff ⟨0, hm⟩ * b.coeff ⟨0, hm⟩ := by
  rw [TruncPoly.mul_coeff]
  let z : Fin m := ⟨0, hm⟩
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp [z]
    · intro j _ hjz
      have hj0 : j.1 ≠ 0 := fun h => hjz (Fin.ext h)
      simp [hj0]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  · intro i _ hiz
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi0 : i.1 ≠ 0 := fun h => hiz (Fin.ext h)
    simp [hi0]
  · intro hz; exact absurd (Finset.mem_univ z) hz

/-- Any element with `polyVal x ≥ 1` has `x ^ m = 0` in `TruncPoly F m`. -/
lemma pow_eq_zero_of_one_le_polyVal [CommRing F] {x : TruncPoly F m}
    (hx : 1 ≤ polyVal x) : x ^ m = 0 := by
  have hpow : ∀ k : ℕ, min m k ≤ polyVal (x ^ k) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [pow_succ]
      have h := le_polyVal_mul ih hx
      have hmin : min m (k + 1) ≤ min m (min m k + 1) := by omega
      exact le_trans hmin h
  have hm_le : m ≤ polyVal (x ^ m) := by simpa using hpow m
  have hm_eq : polyVal (x ^ m) = m := le_antisymm (polyVal_le _) hm_le
  exact (polyVal_eq_m_iff _).mp hm_eq

/-- If `x : TruncPoly F m` satisfies `1 ≤ polyVal x`, then `1 + x` is a unit. -/
lemma isUnit_one_add_of_one_le_polyVal [CommRing F] {x : TruncPoly F m}
    (hx : 1 ≤ polyVal x) : IsUnit (1 + x) := by
  have hneg : 1 ≤ polyVal (-x) := by rwa [polyVal_neg]
  have hnil : (-x) ^ m = 0 := pow_eq_zero_of_one_le_polyVal hneg
  let inv : TruncPoly F m := ∑ k ∈ Finset.range m, (-x) ^ k
  have hmul : (1 + x) * inv = 1 := by
    have hgeom : inv * (-x - 1) = (-x) ^ m - 1 := geom_sum_mul (-x) m
    have h1 : (1 + x) * inv = -(inv * (-x - 1)) := by ring
    rw [h1, hgeom, hnil]
    ring
  exact isUnit_iff_exists_inv.mpr ⟨inv, hmul⟩

/-- For any `u : TruncPoly F m`, `1 + tPow 1 * u` is always a unit. -/
lemma isUnit_one_add_tPow_mul [CommRing F] (u : TruncPoly F m) :
    IsUnit (1 + tPow 1 * u) := by
  cases m with
  | zero =>
    have h1 : (1 + tPow 1 * u : TruncPoly F 0) = 1 := Subsingleton.elim _ _
    rw [h1]
    exact isUnit_one
  | succ n =>
    apply isUnit_one_add_of_one_le_polyVal
    rw [le_polyVal_iff (Nat.succ_pos n)]
    intro j hj
    have hj0 : j.1 = 0 := by omega
    rw [tPow_mul_coeff]
    simp [hj0]

/-- For any `u : TruncPoly F m`, `1 - tPow 1 * u` is always a unit. -/
lemma isUnit_one_sub_tPow_mul [CommRing F] (u : TruncPoly F m) :
    IsUnit (1 - tPow 1 * u) := by
  have h : (1 - tPow 1 * u : TruncPoly F m) = 1 + tPow 1 * (-u) := by ring
  rw [h]
  exact isUnit_one_add_tPow_mul (-u)

/-- In `TruncPoly F m` over a field `F` with `0 < m`, `x` is a unit iff `x.coeff 0 ≠ 0`. -/
lemma isUnit_iff_coeff_zero_ne_zero [Field F] (hm : 0 < m) (x : TruncPoly F m) :
    IsUnit x ↔ x.coeff ⟨0, hm⟩ ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul : (u.val * u⁻¹.val).coeff ⟨0, hm⟩ = 1 := by
      simp
    rw [mul_coeff_zero hm, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hx0
    let c : TruncPoly F m := algebraMap F (TruncPoly F m) (x.coeff ⟨0, hm⟩)⁻¹
    let y : TruncPoly F m := c * x - 1
    have hc_coeff : ∀ j : Fin m, (c * x).coeff j = (x.coeff ⟨0, hm⟩)⁻¹ * x.coeff j := by
      intro j
      rw [← Algebra.smul_def]
      rfl
    have hy1 : 1 ≤ polyVal y := by
      rw [le_polyVal_iff hm]
      intro j hj
      have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      rw [hj0]
      simp [y, hc_coeff, inv_mul_cancel₀ hx0]
    have h1y : IsUnit (1 + y) := isUnit_one_add_of_one_le_polyVal hy1
    have hcx : c * x = 1 + y := by simp [y]
    rw [← hcx] at h1y
    exact isUnit_of_mul_isUnit_right h1y

lemma unit_mul_ringInverse_cancel [CommRing F] {a : TruncPoly F m} (ha : IsUnit a) :
    a * Ring.inverse a = 1 :=
  Ring.mul_inverse_cancel a ha

lemma ringInverse_mul_unit_cancel [CommRing F] {a : TruncPoly F m} (ha : IsUnit a) :
    Ring.inverse a * a = 1 :=
  Ring.inverse_mul_cancel a ha

lemma ringInverse_eq_of_mul_eq_one [CommRing F] {a b : TruncPoly F m} (h : a * b = 1) :
    Ring.inverse a = b := by
  have ha : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, h⟩
  calc
    Ring.inverse a = Ring.inverse a * (a * b) := by rw [h, mul_one]
    _ = (Ring.inverse a * a) * b := by rw [mul_assoc]
    _ = b := by rw [ringInverse_mul_unit_cancel ha, one_mul]

lemma ringInverse_mul [CommRing F] {a b : TruncPoly F m} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  apply ringInverse_eq_of_mul_eq_one
  calc
    (a * b) * (Ring.inverse b * Ring.inverse a)
        = a * (b * Ring.inverse b) * Ring.inverse a := by ring
    _ = a * 1 * Ring.inverse a := by rw [unit_mul_ringInverse_cancel hb]
    _ = a * Ring.inverse a := by rw [mul_one]
    _ = 1 := unit_mul_ringInverse_cancel ha

end UnitsAndNilpotence

section RadialProj1Sep

variable {F : Type*} {m : ℕ}

/-- Canonical 1-separated radial direction `[q.1 - p.1 : q.2 - p.2] ∈ ℙ¹(R_m)`:
- `some (false, dy * dx⁻¹)` when `dx` is a unit,
- `some (true, dx * dy⁻¹)` when `dx` is not a unit and `dy` is a unit,
- `none` when neither `dx` nor `dy` is a unit (non-1-separated pair). -/
noncomputable def projDir1Sep [CommRing F]
    (p q : TruncPoly F m × TruncPoly F m) : Option (Bool × TruncPoly F m) :=
  letI := Classical.dec (IsUnit (q.1 - p.1))
  letI := Classical.dec (IsUnit (q.2 - p.2))
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  if IsUnit dx then
    some (false, dy * Ring.inverse dx)
  else if IsUnit dy then
    some (true, dx * Ring.inverse dy)
  else
    none

/-- Finite set of 1-separated radial directions from `p` to points of `B`. -/
noncomputable def radialProj1Sep [CommRing F] [DecidableEq F]
    (p : TruncPoly F m × TruncPoly F m)
    (B : Finset (TruncPoly F m × TruncPoly F m)) :
    Finset (Bool × TruncPoly F m) :=
  B.biUnion fun q => (projDir1Sep p q).toFinset

lemma mem_radialProj1Sep [CommRing F] [DecidableEq F]
    {p : TruncPoly F m × TruncPoly F m}
    {B : Finset (TruncPoly F m × TruncPoly F m)}
    {d : Bool × TruncPoly F m} :
    d ∈ radialProj1Sep p B ↔ ∃ q ∈ B, projDir1Sep p q = some d := by
  simp [radialProj1Sep, Option.mem_toFinset]

/-- The `SL₃(O_K)` projective transformation
`T(u, v) = (u * (1 + t * u)⁻¹, v * (1 + t * u)⁻¹)` on `TruncPoly F m × TruncPoly F m`. -/
noncomputable def sl3TransT [CommRing F]
    (p : TruncPoly F m × TruncPoly F m) : TruncPoly F m × TruncPoly F m :=
  let inv := Ring.inverse (1 + tPow 1 * p.1)
  (p.1 * inv, p.2 * inv)

/-- Explicit inverse of `sl3TransT`:
`T⁻¹(x, y) = (x * (1 - t * x)⁻¹, y * (1 - t * x)⁻¹)`. -/
noncomputable def sl3TransTInv [CommRing F]
    (p : TruncPoly F m × TruncPoly F m) : TruncPoly F m × TruncPoly F m :=
  let inv := Ring.inverse (1 - tPow 1 * p.1)
  (p.1 * inv, p.2 * inv)

lemma sl3TransTInv_sl3TransT [CommRing F] (p : TruncPoly F m × TruncPoly F m) :
    sl3TransTInv (sl3TransT p) = p := by
  rcases p with ⟨u, v⟩
  unfold sl3TransTInv sl3TransT
  set a : TruncPoly F m := 1 + tPow 1 * u
  have ha : IsUnit a := isUnit_one_add_tPow_mul u
  have hinv_a : a * Ring.inverse a = 1 := unit_mul_ringInverse_cancel ha
  have hden : (1 - tPow 1 * (u * Ring.inverse a)) * a = 1 := by
    calc
      (1 - tPow 1 * (u * Ring.inverse a)) * a
          = a - (tPow 1 * u) * (a * Ring.inverse a) := by ring
      _ = (1 + tPow 1 * u) - (tPow 1 * u) * 1 := by rw [hinv_a]
      _ = 1 := by ring
  have hring : Ring.inverse (1 - tPow 1 * (u * Ring.inverse a)) = a :=
    ringInverse_eq_of_mul_eq_one hden
  simp only [hring]
  apply Prod.ext
  · calc
      u * Ring.inverse a * a = u * (a * Ring.inverse a) := by ring
      _ = u := by rw [hinv_a, mul_one]
  · calc
      v * Ring.inverse a * a = v * (a * Ring.inverse a) := by ring
      _ = v := by rw [hinv_a, mul_one]

lemma sl3TransT_sl3TransTInv [CommRing F] (p : TruncPoly F m × TruncPoly F m) :
    sl3TransT (sl3TransTInv p) = p := by
  rcases p with ⟨x, y⟩
  unfold sl3TransT sl3TransTInv
  set b : TruncPoly F m := 1 - tPow 1 * x
  have hb : IsUnit b := isUnit_one_sub_tPow_mul x
  have hinv_b : b * Ring.inverse b = 1 := unit_mul_ringInverse_cancel hb
  have hden : (1 + tPow 1 * (x * Ring.inverse b)) * b = 1 := by
    calc
      (1 + tPow 1 * (x * Ring.inverse b)) * b
          = b + (tPow 1 * x) * (b * Ring.inverse b) := by ring
      _ = (1 - tPow 1 * x) + (tPow 1 * x) * 1 := by rw [hinv_b]
      _ = 1 := by ring
  have hring : Ring.inverse (1 + tPow 1 * (x * Ring.inverse b)) = b :=
    ringInverse_eq_of_mul_eq_one hden
  simp only [hring]
  apply Prod.ext
  · calc
      x * Ring.inverse b * b = x * (b * Ring.inverse b) := by ring
      _ = x := by rw [hinv_b, mul_one]
  · calc
      y * Ring.inverse b * b = y * (b * Ring.inverse b) := by ring
      _ = y := by rw [hinv_b, mul_one]

/-- `sl3TransT` is a bijection on `TruncPoly F m × TruncPoly F m`. -/
theorem sl3TransT_bijective [CommRing F] :
    Function.Bijective (sl3TransT (F := F) (m := m)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨sl3TransTInv, sl3TransTInv_sl3TransT, sl3TransT_sl3TransTInv⟩

/-- Explicit induced bijection on `ℙ¹(R_m)` (represented by `Bool × TruncPoly F m`)
associated to `sl3TransT` at basepoint `p = (u₀, v₀)`. -/
noncomputable def sl3DirMap [CommRing F] (p : TruncPoly F m × TruncPoly F m) :
    Bool × TruncPoly F m → Bool × TruncPoly F m
  | (false, s) => (false, (1 + tPow 1 * p.1) * s - tPow 1 * p.2)
  | (true, s) => (true, s * Ring.inverse ((1 + tPow 1 * p.1) - tPow 1 * p.2 * s))

/-- Explicit inverse of `sl3DirMap p`. -/
noncomputable def sl3DirMapInv [CommRing F] (p : TruncPoly F m × TruncPoly F m) :
    Bool × TruncPoly F m → Bool × TruncPoly F m
  | (false, w) => (false, Ring.inverse (1 + tPow 1 * p.1) * (w + tPow 1 * p.2))
  | (true, w) => (true, (1 + tPow 1 * p.1) * w * Ring.inverse (1 + tPow 1 * p.2 * w))

lemma sl3DirMapInv_sl3DirMap [CommRing F] (p : TruncPoly F m × TruncPoly F m)
    (d : Bool × TruncPoly F m) :
    sl3DirMapInv p (sl3DirMap p d) = d := by
  rcases p with ⟨u₀, v₀⟩
  set a₀ : TruncPoly F m := 1 + tPow 1 * u₀
  have ha₀ : IsUnit a₀ := isUnit_one_add_tPow_mul u₀
  have hinv_a₀ : a₀ * Ring.inverse a₀ = 1 := unit_mul_ringInverse_cancel ha₀
  rcases d with ⟨b, s⟩
  cases b
  · simp only [sl3DirMap, sl3DirMapInv, Prod.mk.injEq, true_and]
    calc
      Ring.inverse a₀ * (a₀ * s - tPow 1 * v₀ + tPow 1 * v₀)
          = (a₀ * Ring.inverse a₀) * s := by ring
      _ = s := by rw [hinv_a₀, one_mul]
  · simp only [sl3DirMap, sl3DirMapInv, Prod.mk.injEq, true_and]
    set den : TruncPoly F m := a₀ - tPow 1 * v₀ * s
    have hden_eq : den = 1 + tPow 1 * (u₀ - v₀ * s) := by simp only [den, a₀]; ring
    have hden : IsUnit den := by rw [hden_eq]; exact isUnit_one_add_tPow_mul (u₀ - v₀ * s)
    have hinv_den : den * Ring.inverse den = 1 := unit_mul_ringInverse_cancel hden
    set w : TruncPoly F m := s * Ring.inverse den
    have h1 : (1 + tPow 1 * v₀ * w) * (den * Ring.inverse a₀) = 1 := by
      calc
        (1 + tPow 1 * v₀ * (s * Ring.inverse den)) * (den * Ring.inverse a₀)
            = (den + tPow 1 * v₀ * s * (den * Ring.inverse den)) * Ring.inverse a₀ := by ring
        _ = (a₀ - tPow 1 * v₀ * s + tPow 1 * v₀ * s * 1) * Ring.inverse a₀ := by
              rw [hinv_den]
        _ = a₀ * Ring.inverse a₀ := by ring
        _ = 1 := hinv_a₀
    have hring : Ring.inverse (1 + tPow 1 * v₀ * w) = den * Ring.inverse a₀ :=
      ringInverse_eq_of_mul_eq_one h1
    rw [hring]
    calc
      a₀ * (s * Ring.inverse den) * (den * Ring.inverse a₀)
          = s * (a₀ * Ring.inverse a₀) * (den * Ring.inverse den) := by ring
      _ = s := by rw [hinv_a₀, hinv_den, mul_one, mul_one]

lemma sl3DirMap_injective [CommRing F] (p : TruncPoly F m × TruncPoly F m) :
    Function.Injective (sl3DirMap p) :=
  Function.LeftInverse.injective (sl3DirMapInv_sl3DirMap p)

/-- Exact equivariance of `projDir1Sep` under `sl3TransT`. -/
lemma projDir1Sep_sl3TransT [Field F] (p q : TruncPoly F m × TruncPoly F m) :
    projDir1Sep (sl3TransT p) (sl3TransT q) = (projDir1Sep p q).map (sl3DirMap p) := by
  rcases p with ⟨u₀, v₀⟩
  rcases q with ⟨u, v⟩
  set a₀ : TruncPoly F m := 1 + tPow 1 * u₀
  set a : TruncPoly F m := 1 + tPow 1 * u
  have ha₀ : IsUnit a₀ := isUnit_one_add_tPow_mul u₀
  have ha : IsUnit a := isUnit_one_add_tPow_mul u
  have haa₀ : IsUnit (a * a₀) := ha.mul ha₀
  have hinv_a₀ : a₀ * Ring.inverse a₀ = 1 := unit_mul_ringInverse_cancel ha₀
  have hinv_a : a * Ring.inverse a = 1 := unit_mul_ringInverse_cancel ha
  set dx : TruncPoly F m := u - u₀
  set dy : TruncPoly F m := v - v₀
  set dx' : TruncPoly F m := (sl3TransT (u, v)).1 - (sl3TransT (u₀, v₀)).1
  set dy' : TruncPoly F m := (sl3TransT (u, v)).2 - (sl3TransT (u₀, v₀)).2
  have hdx' : dx' = dx * (Ring.inverse a * Ring.inverse a₀) := by
    change u * Ring.inverse a - u₀ * Ring.inverse a₀ = (u - u₀) * (Ring.inverse a * Ring.inverse a₀)
    calc
      u * Ring.inverse a - u₀ * Ring.inverse a₀
          = u * Ring.inverse a * (a₀ * Ring.inverse a₀) -
              u₀ * Ring.inverse a₀ * (a * Ring.inverse a) := by rw [hinv_a₀, hinv_a, mul_one, mul_one]
      _ = (u * (1 + tPow 1 * u₀) - u₀ * (1 + tPow 1 * u)) *
              (Ring.inverse a * Ring.inverse a₀) := by ring
      _ = (u - u₀) * (Ring.inverse a * Ring.inverse a₀) := by ring
  have hdy' : dy' = (a₀ * dy - tPow 1 * v₀ * dx) * (Ring.inverse a * Ring.inverse a₀) := by
    change v * Ring.inverse a - v₀ * Ring.inverse a₀ = _
    calc
      v * Ring.inverse a - v₀ * Ring.inverse a₀
          = v * Ring.inverse a * (a₀ * Ring.inverse a₀) -
              v₀ * Ring.inverse a₀ * (a * Ring.inverse a) := by rw [hinv_a₀, hinv_a, mul_one, mul_one]
      _ = (v * (1 + tPow 1 * u₀) - v₀ * (1 + tPow 1 * u)) *
              (Ring.inverse a * Ring.inverse a₀) := by ring
      _ = ((1 + tPow 1 * u₀) * (v - v₀) - tPow 1 * v₀ * (u - u₀)) *
              (Ring.inverse a * Ring.inverse a₀) := by ring
  have hscale : IsUnit (Ring.inverse a * Ring.inverse a₀) := by
    rw [← ringInverse_mul ha₀ ha]
    exact (ha₀.mul ha).ringInverse
  have hdx_iff : IsUnit dx' ↔ IsUnit dx := by
    rw [hdx', IsUnit.mul_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hscale⟩⟩
  have hdy_iff : IsUnit dy' ↔ IsUnit (a₀ * dy - tPow 1 * v₀ * dx) := by
    rw [hdy', IsUnit.mul_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hscale⟩⟩
  have hdy_unit_iff : IsUnit (a₀ * dy - tPow 1 * v₀ * dx) ↔ IsUnit dy := by
    cases m with
    | zero =>
      have h1 : (a₀ * dy - tPow 1 * v₀ * dx : TruncPoly F 0) = dy := Subsingleton.elim _ _
      rw [h1]
    | succ n =>
      have hm : 0 < n + 1 := Nat.succ_pos n
      rw [isUnit_iff_coeff_zero_ne_zero hm, isUnit_iff_coeff_zero_ne_zero hm]
      have ha₀0 : a₀.coeff ⟨0, hm⟩ = 1 := by
        simp [a₀, tPow_mul_coeff]
      have ht0 : (tPow 1 * (v₀ * dx)).coeff ⟨0, hm⟩ = 0 := by
        simp [tPow_mul_coeff]
      have hsub : (a₀ * dy - tPow 1 * v₀ * dx).coeff ⟨0, hm⟩ = dy.coeff ⟨0, hm⟩ := by
        rw [TruncPoly.sub_coeff, mul_coeff_zero hm, ha₀0, one_mul, mul_assoc, ht0, sub_zero]
      rw [hsub]
  unfold projDir1Sep
  change (letI := Classical.dec (IsUnit dx'); letI := Classical.dec (IsUnit dy');
    if IsUnit dx' then some (false, dy' * Ring.inverse dx')
    else if IsUnit dy' then some (true, dx' * Ring.inverse dy')
    else none) =
    (letI := Classical.dec (IsUnit dx); letI := Classical.dec (IsUnit dy);
    if IsUnit dx then some (false, dy * Ring.inverse dx)
    else if IsUnit dy then some (true, dx * Ring.inverse dy)
    else none).map (sl3DirMap (u₀, v₀))
  by_cases hdx : IsUnit dx
  · have hdx'u : IsUnit dx' := hdx_iff.mpr hdx
    simp only [hdx, hdx'u, ↓reduceIte, Option.map_some, sl3DirMap, Option.some.injEq,
      Prod.mk.injEq, true_and]
    rw [hdx', hdy', ringInverse_mul hdx hscale]
    have hsc_inv : (Ring.inverse a * Ring.inverse a₀) *
        Ring.inverse (Ring.inverse a * Ring.inverse a₀) = 1 :=
      unit_mul_ringInverse_cancel hscale
    have hdx_inv : dx * Ring.inverse dx = 1 := unit_mul_ringInverse_cancel hdx
    calc
      (a₀ * dy - tPow 1 * v₀ * dx) * (Ring.inverse a * Ring.inverse a₀) *
          (Ring.inverse (Ring.inverse a * Ring.inverse a₀) * Ring.inverse dx)
          = (a₀ * dy - tPow 1 * v₀ * dx) *
              ((Ring.inverse a * Ring.inverse a₀) *
                Ring.inverse (Ring.inverse a * Ring.inverse a₀)) * Ring.inverse dx := by ring
      _ = (a₀ * dy - tPow 1 * v₀ * dx) * 1 * Ring.inverse dx := by rw [hsc_inv]
      _ = a₀ * (dy * Ring.inverse dx) - tPow 1 * v₀ * (dx * Ring.inverse dx) := by ring
      _ = a₀ * (dy * Ring.inverse dx) - tPow 1 * v₀ := by rw [hdx_inv, mul_one]
  · have hdx'n : ¬ IsUnit dx' := fun h => hdx (hdx_iff.mp h)
    by_cases hdy : IsUnit dy
    · have hnum : IsUnit (a₀ * dy - tPow 1 * v₀ * dx) := hdy_unit_iff.mpr hdy
      have hdy'u : IsUnit dy' := hdy_iff.mpr hnum
      simp only [hdx, hdx'n, hdy, hdy'u, ↓reduceIte, Option.map_some, sl3DirMap,
        Option.some.injEq, Prod.mk.injEq, true_and]
      rw [hdx', hdy', ringInverse_mul hnum hscale]
      have hsc_inv : (Ring.inverse a * Ring.inverse a₀) *
          Ring.inverse (Ring.inverse a * Ring.inverse a₀) = 1 :=
        unit_mul_ringInverse_cancel hscale
      have hdy_inv : dy * Ring.inverse dy = 1 := unit_mul_ringInverse_cancel hdy
      set s : TruncPoly F m := dx * Ring.inverse dy
      have hden_eq : a₀ * dy - tPow 1 * v₀ * dx = (a₀ - tPow 1 * v₀ * s) * dy := by
        symm
        calc
          (a₀ - tPow 1 * v₀ * s) * dy
              = a₀ * dy - tPow 1 * v₀ * dx * (dy * Ring.inverse dy) := by
                  simp only [s]; ring
          _ = a₀ * dy - tPow 1 * v₀ * dx := by rw [hdy_inv, mul_one]
      have hden_u : IsUnit (a₀ - tPow 1 * v₀ * s) := by
        have h : a₀ - tPow 1 * v₀ * s = 1 + tPow 1 * (u₀ - v₀ * s) := by simp only [a₀]; ring
        rw [h]
        exact isUnit_one_add_tPow_mul (u₀ - v₀ * s)
      rw [hden_eq, ringInverse_mul hden_u hdy]
      calc
        dx * (Ring.inverse a * Ring.inverse a₀) *
            (Ring.inverse (Ring.inverse a * Ring.inverse a₀) *
              (Ring.inverse dy * Ring.inverse (a₀ - tPow 1 * v₀ * s)))
            = (dx * Ring.inverse dy) *
                ((Ring.inverse a * Ring.inverse a₀) *
                  Ring.inverse (Ring.inverse a * Ring.inverse a₀)) *
                Ring.inverse (a₀ - tPow 1 * v₀ * s) := by ring
        _ = s * Ring.inverse (a₀ - tPow 1 * v₀ * s) := by rw [hsc_inv, mul_one]
    · have hdy'n : ¬ IsUnit dy' := fun h => hdy (hdy_unit_iff.mp (hdy_iff.mp h))
      simp [hdx, hdx'n, hdy, hdy'n]

/-- Exact `SL₃(O_K)` radial projection equivariance:
`|radialProj1Sep (T p) (T '' B)| = |radialProj1Sep p B|`. -/
theorem sl3TransT_radial_equivariant [Field F] [DecidableEq F]
    (p : TruncPoly F m × TruncPoly F m)
    (B : Finset (TruncPoly F m × TruncPoly F m)) :
    (radialProj1Sep (sl3TransT p) (B.image sl3TransT)).card =
      (radialProj1Sep p B).card := by
  have himg :
      radialProj1Sep (sl3TransT p) (B.image sl3TransT) =
        (radialProj1Sep p B).image (sl3DirMap p) := by
    ext d
    simp only [mem_radialProj1Sep, Finset.mem_image]
    constructor
    · rintro ⟨q', ⟨q, hqB, rfl⟩, hdir⟩
      rw [projDir1Sep_sl3TransT] at hdir
      rcases Option.map_eq_some_iff.mp hdir with ⟨d₀, hd₀, rfl⟩
      exact ⟨d₀, ⟨q, hqB, hd₀⟩, rfl⟩
    · rintro ⟨d₀, ⟨q, hqB, hd₀⟩, rfl⟩
      refine ⟨sl3TransT q, ⟨q, hqB, rfl⟩, ?_⟩
      rw [projDir1Sep_sl3TransT, hd₀]
      rfl
  rw [himg, Finset.card_image_of_injective _ (sl3DirMap_injective p)]

end RadialProj1Sep

/-! ## Section 2: Projective Subfield Plane `T(O_F²)` and Outside-Point Rigidity -/

section ProjectiveSubfieldPlane

variable {F : Type*} {m : ℕ}

/-- `sharpSubring d` is closed under `Ring.inverse` of units in `TruncPoly F m`. -/
lemma ringInverse_mem_sharpSubring [Field F] (d : ℕ) {x : TruncPoly F m}
    (hx : x ∈ sharpSubring (F := F) (m := m) d) (hu : IsUnit x) :
    Ring.inverse x ∈ sharpSubring (F := F) (m := m) d := by
  cases m with
  | zero =>
    intro j
    exact Fin.elim0 j
  | succ n =>
    have hm : 0 < n + 1 := Nat.succ_pos n
    have hx0 : x.coeff ⟨0, hm⟩ ≠ 0 := (isUnit_iff_coeff_zero_ne_zero hm x).mp hu
    let c : F := (x.coeff ⟨0, hm⟩)⁻¹
    let y : TruncPoly F (n + 1) := c • x - 1
    have hy_mem : y ∈ sharpSubring (F := F) (m := n + 1) d :=
      Submodule.sub_mem _ (Submodule.smul_mem _ c hx) (one_mem_sharpSubring d)
    have hy1 : 1 ≤ polyVal y := by
      rw [le_polyVal_iff hm]
      intro j hj
      have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      rw [hj0]
      change c * x.coeff ⟨0, hm⟩ - 1 = 0
      dsimp only [c]
      rw [inv_mul_cancel₀ hx0, sub_self]
    have hnil : (-y) ^ (n + 1) = 0 :=
      pow_eq_zero_of_one_le_polyVal (by rwa [polyVal_neg])
    let inv1y : TruncPoly F (n + 1) := ∑ k ∈ Finset.range (n + 1), (-y) ^ k
    have hpow_mem : ∀ k : ℕ, (-y) ^ k ∈ sharpSubring (F := F) (m := n + 1) d := by
      intro k
      induction k with
      | zero =>
        simpa using one_mem_sharpSubring (F := F) (m := n + 1) d
      | succ k ih =>
        rw [pow_succ]
        exact mul_mem_sharpSubring d ih (Submodule.neg_mem _ hy_mem)
    have hinv1y_mem : inv1y ∈ sharpSubring (F := F) (m := n + 1) d :=
      Submodule.sum_mem (sharpSubring d) fun k _ => hpow_mem k
    have hgeom : (1 + y) * inv1y = 1 := by
      have hg : inv1y * (-y - 1) = (-y) ^ (n + 1) - 1 := geom_sum_mul (-y) (n + 1)
      have h1 : (1 + y) * inv1y = -(inv1y * (-y - 1)) := by ring
      rw [h1, hg, hnil]
      ring
    have hmul : x * (c • inv1y) = 1 := by
      calc
        x * (c • inv1y) = (c • x) * inv1y := by rw [mul_smul_comm, smul_mul_assoc]
        _ = (1 + y) * inv1y := by simp [y]
        _ = 1 := hgeom
    rw [ringInverse_eq_of_mul_eq_one hmul]
    exact Submodule.smul_mem _ c hinv1y_mem

/-- Finite set of elements of the even subfield subring `O_F = F[[t²]]/(t^m)` in `TruncPoly F m`. -/
def evenFinset (F : Type*) (m : ℕ) [CommRing F] [Fintype F] [DecidableEq F] :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, ¬ (2 ∣ j.1) → x.coeff j = 0)

lemma mem_evenFinset_iff [CommRing F] [Fintype F] [DecidableEq F] (x : TruncPoly F m) :
    x ∈ evenFinset F m ↔ x ∈ sharpSubring (F := F) (m := m) 2 := by
  simp [evenFinset, sharpSubring]

/-- Elements of `evenFinset F m` with vanishing constant term. -/
def evenFinsetZero (F : Type*) (m : ℕ) [CommRing F] [Fintype F] [DecidableEq F] (hm : 0 < m) :
    Finset (TruncPoly F m) :=
  (evenFinset F m).filter (fun x : TruncPoly F m => x.coeff ⟨0, hm⟩ = 0)

lemma evenFinset_card (F : Type*) (m : ℕ) [CommRing F] [Fintype F] [DecidableEq F] :
    (evenFinset F m).card = Fintype.card F ^ ((m + 1) / 2) := by
  let e : {x : TruncPoly F m // x ∈ evenFinset F m} ≃ (Fin ((m + 1) / 2) → F) :=
    { toFun := fun x k => x.1.coeff ⟨2 * k.1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun j => if h : 2 ∣ j.1 then f ⟨j.1 / 2, by omega⟩ else 0⟩, by
          rw [mem_evenFinset_iff]
          intro j hj
          simp [hj]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext j
        by_cases h2 : 2 ∣ j.1
        · simp only [h2, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
        · simp only [h2, ↓reduceDIte]
          exact ((mem_evenFinset_iff x).mp hx j h2).symm
      right_inv := fun f => by
        funext k
        have h2 : 2 ∣ 2 * k.1 := dvd_mul_right 2 k.1
        simp only [h2, ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

lemma evenFinsetZero_card_even (F : Type*) (n : ℕ) (hn : 1 ≤ n)
    [CommRing F] [Fintype F] [DecidableEq F] :
    (evenFinsetZero F (2 * n) (by omega)).card = Fintype.card F ^ (n - 1) := by
  have hm : 0 < 2 * n := by omega
  let e : {x : TruncPoly F (2 * n) // x ∈ evenFinsetZero F (2 * n) hm} ≃ (Fin (n - 1) → F) :=
    { toFun := fun x k => x.1.coeff ⟨2 * (k.1 + 1), by omega⟩
      invFun := fun f =>
        ⟨⟨fun j => if h : 2 ∣ j.1 ∧ 0 < j.1 then f ⟨j.1 / 2 - 1, by omega⟩ else 0⟩, by
          rw [evenFinsetZero, Finset.mem_filter, mem_evenFinset_iff]
          refine ⟨fun j hj => ?_, ?_⟩
          · have hnot : ¬ (2 ∣ j.1 ∧ 0 < j.1) := fun h => hj h.1
            simp [hnot]
          · simp⟩
      left_inv := fun ⟨x, hx⟩ => by
        rw [evenFinsetZero, Finset.mem_filter, mem_evenFinset_iff] at hx
        apply Subtype.ext
        ext j
        dsimp only
        split_ifs with h
        · congr 1
          ext
          dsimp only
          omega
        · by_cases h2 : 2 ∣ j.1
          · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
            rw [hj0]
            exact hx.2.symm
          · exact (hx.1 j h2).symm
      right_inv := fun f => by
        funext k
        dsimp only
        have h : 2 ∣ 2 * (k.1 + 1) ∧ 0 < 2 * (k.1 + 1) := ⟨dvd_mul_right 2 (k.1 + 1), by omega⟩
        split_ifs
        congr 1
        ext
        dsimp only
        omega }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- The subfield square `O_F² = (F[[t²]]/(t^m))²` in `TruncPoly F m × TruncPoly F m`. -/
def subfieldSquare (F : Type*) (m : ℕ) [CommRing F] [Fintype F] [DecidableEq F] :
    Finset (TruncPoly F m × TruncPoly F m) :=
  evenFinset F m ×ˢ evenFinset F m

/-- The projective subfield plane `T(O_F²)` under `sl3TransT`. -/
noncomputable def projSubfieldPlane (F : Type*) (m : ℕ)
    [CommRing F] [Fintype F] [DecidableEq F] :
    Finset (TruncPoly F m × TruncPoly F m) :=
  (subfieldSquare F m).image sl3TransT

/-- Exact cardinality of `projSubfieldPlane F m`: `|T(O_F²)| = q^(2 * ((m + 1) / 2))`. -/
theorem projSubfieldPlane_card (F : Type*) (m : ℕ)
    [CommRing F] [Fintype F] [DecidableEq F] :
    (projSubfieldPlane F m).card = Fintype.card F ^ (2 * ((m + 1) / 2)) := by
  rw [projSubfieldPlane, Finset.card_image_of_injective _ sl3TransT_bijective.1,
    subfieldSquare, Finset.card_product, evenFinset_card, ← pow_add, two_mul]

/-- Exact characterization of `radialProj1Sep p₀ (subfieldSquare F (2 * n))` for any
`p₀ ∈ subfieldSquare F (2 * n)`. -/
lemma radialProj1Sep_subfieldSquare_eq [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {p₀ : TruncPoly F (2 * n) × TruncPoly F (2 * n)}
    (hp₀ : p₀ ∈ subfieldSquare F (2 * n)) :
    radialProj1Sep p₀ (subfieldSquare F (2 * n)) =
      ({false} ×ˢ evenFinset F (2 * n)) ∪ ({true} ×ˢ evenFinsetZero F (2 * n) (by omega)) := by
  have hm : 0 < 2 * n := by omega
  rcases p₀ with ⟨u₀, v₀⟩
  rw [subfieldSquare, Finset.mem_product, mem_evenFinset_iff, mem_evenFinset_iff] at hp₀
  ext ⟨b, s⟩
  simp only [mem_radialProj1Sep, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    subfieldSquare, mem_evenFinset_iff, evenFinsetZero, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hdir⟩
    have hdx_mem : u - u₀ ∈ sharpSubring (F := F) (m := 2 * n) 2 := Submodule.sub_mem _ hu hp₀.1
    have hdy_mem : v - v₀ ∈ sharpSubring (F := F) (m := 2 * n) 2 := Submodule.sub_mem _ hv hp₀.2
    unfold projDir1Sep at hdir
    dsimp only at hdir
    by_cases hux : IsUnit (u - u₀)
    · simp only [hux, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdir
      rcases hdir with ⟨rfl, rfl⟩
      left
      exact ⟨rfl, mul_mem_sharpSubring 2 hdy_mem (ringInverse_mem_sharpSubring 2 hdx_mem hux)⟩
    · by_cases huy : IsUnit (v - v₀)
      · simp only [hux, huy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl⟩
        right
        refine ⟨rfl, mul_mem_sharpSubring 2 hdx_mem (ringInverse_mem_sharpSubring 2 hdy_mem huy), ?_⟩
        have hdx0 : (u - u₀).coeff ⟨0, hm⟩ = 0 := by
          by_contra hne
          exact hux ((isUnit_iff_coeff_zero_ne_zero hm (u - u₀)).mpr hne)
        rw [mul_coeff_zero hm, hdx0, zero_mul]
      · simp [hux, huy] at hdir
  · rintro (⟨rfl, hs⟩ | ⟨rfl, hs, hs0⟩)
    · refine ⟨(u₀ + 1, v₀ + s), ⟨Submodule.add_mem _ hp₀.1 (one_mem_sharpSubring 2),
        Submodule.add_mem _ hp₀.2 hs⟩, ?_⟩
      unfold projDir1Sep
      have h1 : u₀ + 1 - u₀ = 1 := by ring
      have h2 : v₀ + s - v₀ = s := by ring
      rw [h1, h2]
      have hu1 : IsUnit (1 : TruncPoly F (2 * n)) := isUnit_one
      simp [hu1, Ring.inverse_one]
    · refine ⟨(u₀ + s, v₀ + 1), ⟨Submodule.add_mem _ hp₀.1 hs,
        Submodule.add_mem _ hp₀.2 (one_mem_sharpSubring 2)⟩, ?_⟩
      unfold projDir1Sep
      have h1 : u₀ + s - u₀ = s := by ring
      have h2 : v₀ + 1 - v₀ = 1 := by ring
      rw [h1, h2]
      have hns : ¬ IsUnit s := fun hu => ((isUnit_iff_coeff_zero_ne_zero hm s).mp hu) hs0
      have hu1 : IsUnit (1 : TruncPoly F (2 * n)) := isUnit_one
      simp [hns, hu1, Ring.inverse_one]

/-- Exact sharp half-dimension radial projection cardinality on `projSubfieldPlane F (2 * n)`:
for every `p ∈ projSubfieldPlane F (2 * n)`,
`|radialProj1Sep p (projSubfieldPlane F (2 * n))| = q^n + q^(n - 1)`. -/
theorem projSubfieldPlane_radial_card_even (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {p : TruncPoly F (2 * n) × TruncPoly F (2 * n)}
    (hp : p ∈ projSubfieldPlane F (2 * n)) :
    (radialProj1Sep p (projSubfieldPlane F (2 * n))).card =
      Fintype.card F ^ n + Fintype.card F ^ (n - 1) := by
  rw [projSubfieldPlane, Finset.mem_image] at hp
  rcases hp with ⟨p₀, hp₀, rfl⟩
  rw [projSubfieldPlane, sl3TransT_radial_equivariant,
    radialProj1Sep_subfieldSquare_eq hn hp₀]
  have hdisj :
      Disjoint ({false} ×ˢ evenFinset F (2 * n))
        ({true} ×ˢ evenFinsetZero F (2 * n) (by omega)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hf : x.1 = false := Finset.mem_singleton.mp (Finset.mem_product.mp hx1).1
    have ht : x.1 = true := Finset.mem_singleton.mp (Finset.mem_product.mp hx2).1
    exact Bool.false_ne_true (hf.symm.trans ht)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  simp only [Finset.card_singleton, one_mul]
  rw [evenFinset_card, evenFinsetZero_card_even F n hn]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]

/-- Non-collinearity and affine-subfield escape witness for `projSubfieldPlane F m` (`2 ≤ m`):
1. `(0, 0)`, `T(1, 0)`, `T(0, 1)` lie in `projSubfieldPlane F m` and are non-collinear;
2. `T(1, 0).1` has `t¹`-coefficient `-1 ≠ 0`;
3. `projSubfieldPlane F m` is NOT contained in any `O_F²`-coset `c + (sharpSubring 2)²`. -/
theorem projSubfieldPlane_noncollinear_witness (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) :
    ((0, 0) : TruncPoly F m × TruncPoly F m) ∈ projSubfieldPlane F m ∧
    sl3TransT ((1, 0) : TruncPoly F m × TruncPoly F m) ∈ projSubfieldPlane F m ∧
    sl3TransT ((0, 1) : TruncPoly F m × TruncPoly F m) ∈ projSubfieldPlane F m ∧
    projDir1Sep ((0, 0) : TruncPoly F m × TruncPoly F m) (sl3TransT (1, 0)) ≠
      projDir1Sep ((0, 0) : TruncPoly F m × TruncPoly F m) (sl3TransT (0, 1)) ∧
    (sl3TransT (F := F) (m := m) (1, 0)).1.coeff ⟨1, by omega⟩ = -1 ∧
    ¬ ∃ c : TruncPoly F m × TruncPoly F m,
        ∀ p ∈ projSubfieldPlane F m,
          p.1 - c.1 ∈ sharpSubring (F := F) (m := m) 2 ∧
          p.2 - c.2 ∈ sharpSubring (F := F) (m := m) 2 := by
  have hm0 : 0 < m := by omega
  have h0_mem : (0 : TruncPoly F m) ∈ evenFinset F m :=
    (mem_evenFinset_iff 0).mpr (Submodule.zero_mem _)
  have h1_mem : (1 : TruncPoly F m) ∈ evenFinset F m :=
    (mem_evenFinset_iff 1).mpr (one_mem_sharpSubring 2)
  have hT00 : sl3TransT (F := F) (m := m) (0, 0) = (0, 0) := by
    simp [sl3TransT]
  have hp00 : (0, 0) ∈ projSubfieldPlane F m := by
    rw [← hT00]
    exact Finset.mem_image_of_mem sl3TransT (Finset.mem_product.mpr ⟨h0_mem, h0_mem⟩)
  have hp10 : sl3TransT (1, 0) ∈ projSubfieldPlane F m :=
    Finset.mem_image_of_mem sl3TransT (Finset.mem_product.mpr ⟨h1_mem, h0_mem⟩)
  have hp01 : sl3TransT (0, 1) ∈ projSubfieldPlane F m :=
    Finset.mem_image_of_mem sl3TransT (Finset.mem_product.mpr ⟨h0_mem, h1_mem⟩)
  have hnoncol :
      projDir1Sep ((0, 0) : TruncPoly F m × TruncPoly F m) (sl3TransT (1, 0)) ≠
        projDir1Sep ((0, 0) : TruncPoly F m × TruncPoly F m) (sl3TransT (0, 1)) := by
    rw [← hT00, projDir1Sep_sl3TransT, projDir1Sep_sl3TransT]
    have hdir10 : projDir1Sep (F := F) (m := m) (0, 0) (1, 0) = some (false, 0) := by
      unfold projDir1Sep
      simp
    have hdir01 : projDir1Sep (F := F) (m := m) (0, 0) (0, 1) = some (true, 0) := by
      unfold projDir1Sep
      have h01 : (0 : TruncPoly F m) ≠ 1 := by
        intro h
        have hc := congrArg (fun p : TruncPoly F m => p.coeff ⟨0, hm0⟩) h
        simp at hc
      simp [h01]
    rw [hdir10, hdir01]
    simp [sl3DirMap]
  have hcoeff1 : (sl3TransT (F := F) (m := m) (1, 0)).1.coeff ⟨1, by omega⟩ = -1 := by
    set z : TruncPoly F m := (sl3TransT (1, 0)).1
    have hz_eq : z = Ring.inverse (1 + tPow 1 * 1) := by simp [z, sl3TransT]
    have hprod : (1 + tPow 1 * (1 : TruncPoly F m)) * z = 1 := by
      rw [hz_eq]
      exact unit_mul_ringInverse_cancel (isUnit_one_add_tPow_mul 1)
    have hprod' : z + tPow 1 * z = 1 := by
      have h : (1 + tPow 1 * (1 : TruncPoly F m)) * z = z + tPow 1 * z := by ring
      rwa [← h]
    have hz0 : z.coeff ⟨0, hm0⟩ = 1 := by
      have hc0 := congrArg (fun p : TruncPoly F m => p.coeff ⟨0, hm0⟩) hprod'
      simp [tPow_mul_coeff] at hc0
      exact hc0
    have hc1 := congrArg (fun p : TruncPoly F m => p.coeff ⟨1, by omega⟩) hprod'
    rw [TruncPoly.add_coeff, tPow_mul_coeff] at hc1
    simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_self, TruncPoly.one_coeff, one_ne_zero,
      ↓reduceIte] at hc1
    rw [hz0] at hc1
    exact eq_neg_of_add_eq_zero_left hc1
  have hno_coset :
      ¬ ∃ c : TruncPoly F m × TruncPoly F m,
          ∀ p ∈ projSubfieldPlane F m,
            p.1 - c.1 ∈ sharpSubring (F := F) (m := m) 2 ∧
            p.2 - c.2 ∈ sharpSubring (F := F) (m := m) 2 := by
    rintro ⟨c, hc⟩
    have h1 := (hc (sl3TransT (1, 0)) hp10).1
    have h0 := (hc (0, 0) hp00).1
    have hdiff : (sl3TransT (1, 0)).1 ∈ sharpSubring (F := F) (m := m) 2 := by
      have heq : (sl3TransT (F := F) (m := m) (1, 0)).1 =
          ((sl3TransT (1, 0)).1 - c.1) - ((0 : TruncPoly F m) - c.1) := by ring
      rw [heq]
      exact Submodule.sub_mem _ h1 h0
    have hzero : (sl3TransT (F := F) (m := m) (1, 0)).1.coeff ⟨1, by omega⟩ = 0 :=
      hdiff ⟨1, by omega⟩ (by dsimp only; omega)
    rw [hcoeff1] at hzero
    exact neg_ne_zero.mpr one_ne_zero hzero
  exact ⟨hp00, hp10, hp01, hnoncol, hcoeff1, hno_coset⟩

/-- Helper: even/odd cancellation in `TruncPoly F (2 * n)`:
if `u₁, u₂, v₁, v₂ ∈ sharpSubring 2` satisfy `v₁ * u₂ - v₂ * u₁ = tPow 1 * (v₁ - v₂)`
and `IsUnit v₁`, then `u₁ = u₂` and `v₁ = v₂`. -/
private lemma even_odd_cancel [Field F] {n : ℕ}
    {u₁ u₂ v₁ v₂ : TruncPoly F (2 * n)}
    (hu₁ : u₁ ∈ sharpSubring (F := F) (m := 2 * n) 2)
    (hu₂ : u₂ ∈ sharpSubring (F := F) (m := 2 * n) 2)
    (hv₁ : v₁ ∈ sharpSubring (F := F) (m := 2 * n) 2)
    (hv₂ : v₂ ∈ sharpSubring (F := F) (m := 2 * n) 2)
    (hv₁u : IsUnit v₁)
    (heq : v₁ * u₂ - v₂ * u₁ = tPow 1 * (v₁ - v₂)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hlhs_mem : v₁ * u₂ - v₂ * u₁ ∈ sharpSubring (F := F) (m := 2 * n) 2 :=
    Submodule.sub_mem _ (mul_mem_sharpSubring 2 hv₁ hu₂) (mul_mem_sharpSubring 2 hv₂ hu₁)
  have hdv_mem : v₁ - v₂ ∈ sharpSubring (F := F) (m := 2 * n) 2 :=
    Submodule.sub_mem _ hv₁ hv₂
  have ht_zero : tPow 1 * (v₁ - v₂) = 0 := by
    ext j
    rw [TruncPoly.zero_coeff]
    by_cases h2 : 2 ∣ j.1
    · rw [tPow_mul_coeff]
      by_cases hj1 : 1 ≤ j.1
      · simp only [hj1, ↓reduceDIte]
        exact hdv_mem ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
      · simp [hj1]
    · rw [← heq]
      exact hlhs_mem j h2
  have hv_eq : v₁ = v₂ := by
    apply sub_eq_zero.mp
    ext i
    rw [TruncPoly.zero_coeff]
    by_cases h2 : 2 ∣ i.1
    · have hi1 : i.1 + 1 < 2 * n := by omega
      have hc := congrArg (fun p : TruncPoly F (2 * n) => p.coeff ⟨i.1 + 1, hi1⟩) ht_zero
      rw [tPow_mul_coeff, TruncPoly.zero_coeff] at hc
      have hle : 1 ≤ i.1 + 1 := by omega
      simp only [hle, ↓reduceDIte] at hc
      have hfin : (⟨i.1 + 1 - 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp only; omega)
      rwa [hfin] at hc
    · exact hdv_mem i h2
  subst hv_eq
  have hu_mul : v₁ * (u₂ - u₁) = 0 := by
    have h : v₁ * (u₂ - u₁) = v₁ * u₂ - v₁ * u₁ := by ring
    rw [h, heq, sub_self, mul_zero]
  have hu_eq : u₁ = u₂ := by
    have hsub : u₂ - u₁ = 0 := by
      calc
        u₂ - u₁ = (Ring.inverse v₁ * v₁) * (u₂ - u₁) := by
          rw [ringInverse_mul_unit_cancel hv₁u, one_mul]
        _ = Ring.inverse v₁ * (v₁ * (u₂ - u₁)) := by rw [mul_assoc]
        _ = 0 := by rw [hu_mul, mul_zero]
    exact (sub_eq_zero.mp hsub).symm
  exact ⟨hu_eq, rfl⟩

/-- Outside-point radial projection rigidity for `p_out = (tPow 1, 0)` against
`subfieldSquare F (2 * n)` (`n ≥ 1`):
1. `projDir1Sep (tPow 1, 0)` is injective on
   `{(u, v) ∈ subfieldSquare F (2 * n) | v.coeff 0 ≠ 0}` (and never returns `none` there);
2. `(Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) ≤ |radialProj1Sep (tPow 1, 0) (subfieldSquare F (2 * n))|`;
3. For `2 ≤ n`, this strictly exceeds the on-plane half-dimension value `q^n + q^(n - 1)`. -/
theorem outside_point_radial_injective (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ q₁ ∈ subfieldSquare F (2 * n), ∀ q₂ ∈ subfieldSquare F (2 * n),
      q₁.2.coeff ⟨0, by omega⟩ ≠ 0 → q₂.2.coeff ⟨0, by omega⟩ ≠ 0 →
      projDir1Sep (tPow 1, 0) q₁ = projDir1Sep (tPow 1, 0) q₂ → q₁ = q₂) ∧
    (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) ≤
      (radialProj1Sep (tPow 1, 0) (subfieldSquare F (2 * n))).card ∧
    (2 ≤ n →
      Fintype.card F ^ n + Fintype.card F ^ (n - 1) <
        (radialProj1Sep (tPow 1, 0) (subfieldSquare F (2 * n))).card) := by
  have hm : 0 < 2 * n := by omega
  have hinj :
      ∀ q₁ ∈ subfieldSquare F (2 * n), ∀ q₂ ∈ subfieldSquare F (2 * n),
        q₁.2.coeff ⟨0, hm⟩ ≠ 0 → q₂.2.coeff ⟨0, hm⟩ ≠ 0 →
        projDir1Sep (tPow 1, 0) q₁ = projDir1Sep (tPow 1, 0) q₂ → q₁ = q₂ := by
    rintro ⟨u₁, v₁⟩ hq₁ ⟨u₂, v₂⟩ hq₂ hv₁0 hv₂0 hdir
    rw [subfieldSquare, Finset.mem_product, mem_evenFinset_iff, mem_evenFinset_iff] at hq₁ hq₂
    have hv₁u : IsUnit v₁ := (isUnit_iff_coeff_zero_ne_zero hm v₁).mpr hv₁0
    have hv₂u : IsUnit v₂ := (isUnit_iff_coeff_zero_ne_zero hm v₂).mpr hv₂0
    unfold projDir1Sep at hdir
    simp only [sub_zero] at hdir
    by_cases hu₁ : IsUnit (u₁ - tPow 1) <;> by_cases hu₂ : IsUnit (u₂ - tPow 1)
    · simp only [hu₁, hu₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
        true_and] at hdir
      have hmul : v₁ * (u₂ - tPow 1) = v₂ * (u₁ - tPow 1) := by
        calc
          v₁ * (u₂ - tPow 1)
              = v₁ * (Ring.inverse (u₁ - tPow 1) * (u₁ - tPow 1)) * (u₂ - tPow 1) := by
                  rw [ringInverse_mul_unit_cancel hu₁, mul_one]
          _ = (v₁ * Ring.inverse (u₁ - tPow 1)) * (u₁ - tPow 1) * (u₂ - tPow 1) := by ring
          _ = (v₂ * Ring.inverse (u₂ - tPow 1)) * (u₁ - tPow 1) * (u₂ - tPow 1) := by rw [hdir]
          _ = v₂ * (Ring.inverse (u₂ - tPow 1) * (u₂ - tPow 1)) * (u₁ - tPow 1) := by ring
          _ = v₂ * (u₁ - tPow 1) := by rw [ringInverse_mul_unit_cancel hu₂, mul_one]
      have hrel : v₁ * u₂ - v₂ * u₁ = tPow 1 * (v₁ - v₂) := by
        calc
          v₁ * u₂ - v₂ * u₁ = v₁ * (u₂ - tPow 1) - v₂ * (u₁ - tPow 1) + tPow 1 * (v₁ - v₂) := by ring
          _ = tPow 1 * (v₁ - v₂) := by rw [hmul, sub_self, zero_add]
      rcases even_odd_cancel hq₁.1 hq₂.1 hq₁.2 hq₂.2 hv₁u hrel with ⟨rfl, rfl⟩
      rfl
    · simp [hu₁, hu₂, hv₂u] at hdir
    · simp [hu₁, hu₂, hv₁u] at hdir
    · simp only [hu₁, hu₂, hv₁u, hv₂u, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq, true_and] at hdir
      have hmul : (u₁ - tPow 1) * v₂ = (u₂ - tPow 1) * v₁ := by
        calc
          (u₁ - tPow 1) * v₂
              = (u₁ - tPow 1) * (Ring.inverse v₁ * v₁) * v₂ := by
                  rw [ringInverse_mul_unit_cancel hv₁u, mul_one]
          _ = ((u₁ - tPow 1) * Ring.inverse v₁) * v₁ * v₂ := by ring
          _ = ((u₂ - tPow 1) * Ring.inverse v₂) * v₁ * v₂ := by rw [hdir]
          _ = (u₂ - tPow 1) * (Ring.inverse v₂ * v₂) * v₁ := by ring
          _ = (u₂ - tPow 1) * v₁ := by rw [ringInverse_mul_unit_cancel hv₂u, mul_one]
      have hrel : v₁ * u₂ - v₂ * u₁ = tPow 1 * (v₁ - v₂) := by
        calc
          v₁ * u₂ - v₂ * u₁ = (u₂ - tPow 1) * v₁ - (u₁ - tPow 1) * v₂ + tPow 1 * (v₁ - v₂) := by ring
          _ = tPow 1 * (v₁ - v₂) := by rw [hmul, sub_self, zero_add]
      rcases even_odd_cancel hq₁.1 hq₂.1 hq₁.2 hq₂.2 hv₁u hrel with ⟨rfl, rfl⟩
      rfl
  set goodV : Finset (TruncPoly F (2 * n)) :=
    (evenFinset F (2 * n)).filter (fun v => v.coeff ⟨0, hm⟩ ≠ 0)
  set S : Finset (TruncPoly F (2 * n) × TruncPoly F (2 * n)) :=
    evenFinset F (2 * n) ×ˢ goodV
  have hS_sub : S ⊆ subfieldSquare F (2 * n) := by
    intro q hq
    rw [Finset.mem_product] at hq
    exact Finset.mem_product.mpr ⟨hq.1, (Finset.mem_filter.mp hq.2).1⟩
  have hgoodV_card : goodV.card = (Fintype.card F - 1) * Fintype.card F ^ (n - 1) := by
    have hsdiff : goodV = evenFinset F (2 * n) \ evenFinsetZero F (2 * n) hm := by
      ext v
      simp only [goodV, evenFinsetZero, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hsub : evenFinsetZero F (2 * n) hm ⊆ evenFinset F (2 * n) := Finset.filter_subset _ _
    have hzero : (evenFinsetZero F (2 * n) hm).card = Fintype.card F ^ (n - 1) :=
      evenFinsetZero_card_even F n hn
    have hall : (evenFinset F (2 * n)).card = Fintype.card F ^ n := by
      rw [evenFinset_card]
      have hdiv : (2 * n + 1) / 2 = n := by omega
      rw [hdiv]
    have hpow : Fintype.card F ^ n = Fintype.card F * Fintype.card F ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hall, hzero, hpow,
      Nat.sub_mul, one_mul]
  have hS_card : S.card = (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) := by
    rw [Finset.card_product, evenFinset_card, hgoodV_card]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    have hexp : n + (n - 1) = 2 * n - 1 := by omega
    calc
      Fintype.card F ^ n * ((Fintype.card F - 1) * Fintype.card F ^ (n - 1))
          = (Fintype.card F - 1) * (Fintype.card F ^ n * Fintype.card F ^ (n - 1)) := by ring
      _ = (Fintype.card F - 1) * Fintype.card F ^ (n + (n - 1)) := by rw [← pow_add]
      _ = (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) := by rw [hexp]
  have hsome : ∀ q ∈ S, (projDir1Sep (tPow 1, 0) q).isSome := by
    intro q hq
    have hv0 : q.2.coeff ⟨0, hm⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
    have hvu : IsUnit q.2 := (isUnit_iff_coeff_zero_ne_zero hm q.2).mpr hv0
    unfold projDir1Sep
    simp only [sub_zero]
    by_cases hu : IsUnit (q.1 - tPow 1) <;> simp [hu, hvu]
  have hcard_le :
      S.card ≤ (radialProj1Sep (tPow 1, 0) (subfieldSquare F (2 * n))).card := by
    let f : S → radialProj1Sep (tPow 1, 0) (subfieldSquare F (2 * n)) := fun q =>
      ⟨(projDir1Sep (tPow 1, 0) q.1).get (hsome q.1 q.2), by
        rw [mem_radialProj1Sep]
        exact ⟨q.1, hS_sub q.2, (Option.some_get (hsome q.1 q.2)).symm⟩⟩
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hEq
      have hget : (projDir1Sep (tPow 1, 0) q₁.1).get (hsome q₁.1 q₁.2) =
          (projDir1Sep (tPow 1, 0) q₂.1).get (hsome q₂.1 q₂.2) :=
        congrArg Subtype.val hEq
      have hopt : projDir1Sep (tPow 1, 0) q₁.1 = projDir1Sep (tPow 1, 0) q₂.1 := by
        rw [← Option.some_get (hsome q₁.1 q₁.2), ← Option.some_get (hsome q₂.1 q₂.2), hget]
      have hv₁ : q₁.1.2.coeff ⟨0, hm⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp q₁.2).2).2
      have hv₂ : q₂.1.2.coeff ⟨0, hm⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp q₂.2).2).2
      exact Subtype.ext (hinj q₁.1 (hS_sub q₁.2) q₂.1 (hS_sub q₂.2) hv₁ hv₂ hopt)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hbound :
      (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) ≤
        (radialProj1Sep (tPow 1, 0) (subfieldSquare F (2 * n))).card := by
    rwa [← hS_card]
  refine ⟨hinj, hbound, fun hn2 => ?_⟩
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F - 1 := by omega
  have hlt_pow : Fintype.card F ^ (n - 1) < Fintype.card F ^ n :=
    Nat.pow_lt_pow_right hq2 (by omega)
  have hstep1 : Fintype.card F ^ n + Fintype.card F ^ (n - 1) < 2 * Fintype.card F ^ n := by omega
  have hstep2 : 2 * Fintype.card F ^ n ≤ Fintype.card F ^ (n + 1) := by
    rw [pow_succ, mul_comm (2 : ℕ)]
    exact Nat.mul_le_mul_left _ hq2
  have hstep3 : Fintype.card F ^ (n + 1) ≤ Fintype.card F ^ (2 * n - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hstep4 : Fintype.card F ^ (2 * n - 1) ≤
      (Fintype.card F - 1) * Fintype.card F ^ (2 * n - 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact lt_of_lt_of_le hstep1 (le_trans hstep2 (le_trans hstep3 (le_trans hstep4 hbound)))

end ProjectiveSubfieldPlane

/-! ## Section 3: Three-Tier `F`-Subspace Classification & `M₂ × M₁` vs `M₂ × M₂` Contrast -/

section GrassmannAndModules

/-- Abstract `E`-vector space Grassmann fullness over a finite field extension `K / E`:
if `W ≤ K × K` is an `E`-subspace with `finrank E W ≥ finrank E K + 1`, then:
- for every `lam : K`, there exists `(u, v) ∈ W` with `u ≠ 0` and `v = lam * u`;
- there exists `v : K` with `(0, v) ∈ W` and `v ≠ 0`. -/
theorem subspace_grassmann_fullness
    {E K : Type*} [Field E] [Field K] [Algebra E K] [Module.Finite E K]
    (W : Submodule E (K × K))
    (hW : Module.finrank E K + 1 ≤ Module.finrank E W) :
    (∀ lam : K, ∃ u v : K, (u, v) ∈ W ∧ u ≠ 0 ∧ v = lam * u) ∧
    (∃ v : K, (0, v) ∈ W ∧ v ≠ 0) := by
  constructor
  · intro lam
    let φ : W →ₗ[E] K :=
      { toFun := fun w => w.1.2 - lam * w.1.1
        map_add' := fun x y => by
          simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]
          ring
        map_smul' := fun c x => by
          change c • x.1.2 - lam * (c • x.1.1) = c • (x.1.2 - lam * x.1.1)
          rw [smul_sub, mul_smul_comm] }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank E (LinearMap.range φ) ≤ Module.finrank E K :=
      Submodule.finrank_le (LinearMap.range φ)
    have hker_pos : 1 ≤ Module.finrank E (LinearMap.ker φ) := by omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hrel : w.1.2 = lam * w.1.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp hw_ker)
    have hu_ne : w.1.1 ≠ 0 := by
      intro hu0
      apply hw_ne
      apply Subtype.ext
      apply Prod.ext
      · exact hu0
      · rw [hrel, hu0, mul_zero]
        rfl
    exact ⟨w.1.1, w.1.2, w.2, hu_ne, hrel⟩
  · let ψ : W →ₗ[E] K := (LinearMap.fst E K K).domRestrict W
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange : Module.finrank E (LinearMap.range ψ) ≤ Module.finrank E K :=
      Submodule.finrank_le (LinearMap.range ψ)
    have hker_pos : 1 ≤ Module.finrank E (LinearMap.ker ψ) := by omega
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hu0 : w.1.1 = 0 := LinearMap.mem_ker.mp hw_ker
    have hv_ne : w.1.2 ≠ 0 := by
      intro hv0
      apply hw_ne
      apply Subtype.ext
      apply Prod.ext
      · exact hu0
      · exact hv0
    have hmem : ((0 : K), w.1.2) ∈ W := by
      have heq : ((0 : K), w.1.2) = w.1 := Prod.ext hu0.symm rfl
      rw [heq]
      exact w.2
    exact ⟨w.1.2, hmem, hv_ne⟩

variable {F : Type*} {m : ℕ}

/-- The `R₃` subring `M₁ = sharpSubring 3` (digits `0 mod 3`) as a `Finset` in `TruncPoly F m`. -/
def mod3M1 (F : Type*) (m : ℕ) [CommRing F] [Fintype F] [DecidableEq F] :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, ¬ (3 ∣ j.1) → x.coeff j = 0)

/-- The `R₃`-module `M₂ = sharpModule 3` (digits `0, 1 mod 3`) as a `Finset` in `TruncPoly F m`. -/
def mod3M2 (F : Type*) (m : ℕ) [CommRing F] [Fintype F] [DecidableEq F] :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, j.1 % 3 = 2 → x.coeff j = 0)

lemma mem_mod3M1_iff [CommRing F] [Fintype F] [DecidableEq F] (x : TruncPoly F m) :
    x ∈ mod3M1 F m ↔ x ∈ sharpSubring (F := F) (m := m) 3 := by
  simp [mod3M1, sharpSubring]

lemma mem_mod3M2_iff [CommRing F] [Fintype F] [DecidableEq F] (x : TruncPoly F m) :
    x ∈ mod3M2 F m ↔ x ∈ sharpModule (F := F) (m := m) 3 := by
  simp [mod3M2, sharpModule]

lemma mod3M1_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (mod3M1 F (3 * n)).card = Fintype.card F ^ n := by
  let e : {x : TruncPoly F (3 * n) // x ∈ mod3M1 F (3 * n)} ≃
      sharpSubring (F := F) (m := 3 * n) 3 :=
    { toFun := fun x => ⟨x.1, (mem_mod3M1_iff x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (mem_mod3M1_iff x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (mod3M1 F (3 * n)).card = Nat.card (sharpSubring (F := F) (m := 3 * n) 3) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [hcard, natCard_submodule_eq_pow_finrank,
    sharpSubring_finrank (by omega) ⟨n, rfl⟩, Nat.mul_div_cancel_left n (by omega)]

lemma mod3M2_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (mod3M2 F (3 * n)).card = Fintype.card F ^ (2 * n) := by
  let e : {x : TruncPoly F (3 * n) // x ∈ mod3M2 F (3 * n)} ≃
      sharpModule (F := F) (m := 3 * n) 3 :=
    { toFun := fun x => ⟨x.1, (mem_mod3M2_iff x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (mem_mod3M2_iff x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (mod3M2 F (3 * n)).card = Nat.card (sharpModule (F := F) (m := 3 * n) 3) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [hcard, natCard_submodule_eq_pow_finrank,
    sharpModule_finrank (by omega) ⟨n, rfl⟩, Nat.mul_div_cancel_left n (by omega)]

private lemma mod3M2Zero_card (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    ((mod3M2 F (3 * n)).filter (fun x => x.coeff ⟨0, by omega⟩ = 0)).card =
      Fintype.card F ^ (2 * n - 1) := by
  have hm : 0 < 3 * n := by omega
  let P : Fin (3 * n) → Prop := fun j => j.1 % 3 ≠ 2 ∧ j.1 ≠ 0
  let e : {x : TruncPoly F (3 * n) //
      x ∈ (mod3M2 F (3 * n)).filter (fun x => x.coeff ⟨0, hm⟩ = 0)} ≃
      coordSub (F := F) (m := 3 * n) P :=
    { toFun := fun x => ⟨x.1, fun j hj => by
        have hx := Finset.mem_filter.mp x.2
        by_cases hmod : j.1 % 3 = 2
        · exact (mem_mod3M2_iff x.1).mp hx.1 j hmod
        · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by
            dsimp only [P] at hj
            by_contra hne
            exact hj ⟨hmod, hne⟩)
          rw [hj0]
          exact hx.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨(mem_mod3M2_iff x.1).mpr (fun j hj =>
        x.2 j (fun h => h.1 hj)), x.2 ⟨0, hm⟩ (fun h => h.2 rfl)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard :
      ((mod3M2 F (3 * n)).filter (fun x => x.coeff ⟨0, hm⟩ = 0)).card =
        Nat.card (coordSub (F := F) (m := 3 * n) P) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [hcard, natCard_submodule_eq_pow_finrank, finrank_coordSub]
  have herase :
      Finset.univ.filter P =
        (Finset.univ.filter (fun j : Fin (3 * n) => j.1 % 3 ≠ 2)).erase ⟨0, hm⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, P, ne_eq,
      Fin.ext_iff]
    tauto
  have h0mem : (⟨0, hm⟩ : Fin (3 * n)) ∈
      Finset.univ.filter (fun j : Fin (3 * n) => j.1 % 3 ≠ 2) := by
    simp
  have hfull :
      (Finset.univ.filter (fun j : Fin (3 * n) => j.1 % 3 ≠ 2)).card = 2 * n := by
    have hsm : sharpModule (F := F) (m := 3 * n) 3 =
        coordSub (F := F) (m := 3 * n) (fun j : Fin (3 * n) => j.1 % 3 ≠ 2) := by
      ext x
      simp [sharpModule, coordSub]
    have hfr := sharpModule_finrank (F := F) (m := 3 * n) (by omega : 2 ≤ 3) ⟨n, rfl⟩
    rw [hsm, finrank_coordSub, Nat.mul_div_cancel_left n (by omega)] at hfr
    exact hfr
  rw [herase, Finset.card_erase_of_mem h0mem, hfull]

private lemma geom_even_pow_bound (q : ℕ) (hq : 2 ≤ q) :
    ∀ r : ℕ, 1 + ∑ k ∈ Finset.range r, q ^ (2 * (k + 1)) ≤ q ^ (2 * r + 1)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, zero_add, pow_one]
    omega
  | r + 1 => by
    have ih := geom_even_pow_bound q hq r
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1q : 1 + q ≤ q * q := by nlinarith only [hq]
    calc
      1 + ∑ k ∈ Finset.range r, q ^ (2 * (k + 1)) + q ^ (2 * (r + 1))
          ≤ q ^ (2 * r + 1) + q ^ (2 * (r + 1)) := Nat.add_le_add_right ih _
      _ = q ^ (2 * r + 1) * (1 + q) := by
            have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
            rw [h2, pow_succ]
            ring
      _ ≤ q ^ (2 * r + 1) * (q * q) := Nat.mul_le_mul_left _ h1q
      _ = q ^ (2 * r + 1) * q ^ 2 := by rw [pow_two]
      _ = q ^ (2 * (r + 1) + 1) := by
            have h3 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
            rw [← pow_add, h3]

private lemma mod3_m2_m1_radial_lower (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    Fintype.card F ^ (2 * n) ≤
      (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n))).card := by
  have h1_mem : (1 : TruncPoly F (3 * n)) ∈ mod3M1 F (3 * n) :=
    (mem_mod3M1_iff 1).mpr (one_mem_sharpSubring 3)
  have hsome : ∀ u ∈ mod3M2 F (3 * n), (projDir1Sep (0, 0) (u, (1 : TruncPoly F (3 * n)))).isSome := by
    intro u _
    unfold projDir1Sep
    simp only [sub_zero]
    by_cases hu : IsUnit u <;> simp [hu, isUnit_one]
  let f : mod3M2 F (3 * n) →
      radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n)) := fun u =>
    ⟨(projDir1Sep (0, 0) (u.1, 1)).get (hsome u.1 u.2), by
      rw [mem_radialProj1Sep]
      exact ⟨(u.1, 1), Finset.mem_product.mpr ⟨u.2, h1_mem⟩,
        (Option.some_get (hsome u.1 u.2)).symm⟩⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    have hopt : projDir1Sep (0, 0) (u₁.1, (1 : TruncPoly F (3 * n))) =
        projDir1Sep (0, 0) (u₂.1, (1 : TruncPoly F (3 * n))) := by
      have hget : (projDir1Sep (0, 0) (u₁.1, (1 : TruncPoly F (3 * n)))).get (hsome u₁.1 u₁.2) =
          (projDir1Sep (0, 0) (u₂.1, (1 : TruncPoly F (3 * n)))).get (hsome u₂.1 u₂.2) :=
        congrArg Subtype.val hEq
      rw [← Option.some_get (hsome u₁.1 u₁.2), ← Option.some_get (hsome u₂.1 u₂.2), hget]
    unfold projDir1Sep at hopt
    simp only [sub_zero] at hopt
    apply Subtype.ext
    by_cases h1 : IsUnit u₁.1 <;> by_cases h2 : IsUnit u₂.1
    · simp only [h1, h2, ↓reduceIte, one_mul, Option.some.injEq, Prod.mk.injEq,
        true_and] at hopt
      calc
        u₁.1 = u₁.1 * (Ring.inverse u₂.1 * u₂.1) := by
          rw [ringInverse_mul_unit_cancel h2, mul_one]
        _ = (u₁.1 * Ring.inverse u₁.1) * u₂.1 := by rw [← hopt, mul_assoc]
        _ = u₂.1 := by rw [unit_mul_ringInverse_cancel h1, one_mul]
    · simp [h1, h2, isUnit_one] at hopt
    · simp [h1, h2, isUnit_one] at hopt
    · simp only [h1, h2, isUnit_one, ↓reduceIte, Ring.inverse_one, mul_one,
        Option.some.injEq, Prod.mk.injEq, true_and] at hopt
      exact hopt
  have hle := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_coe, mod3M2_card] using hle

private lemma mod3_m2_m1_radial_upper (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n))).card ≤
      2 * Fintype.card F ^ (2 * n) := by
  have hm : 0 < 3 * n := by omega
  set R := radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n))
  set Rtrue := R.filter (fun d => d.1 = true)
  set Rfalse := R.filter (fun d => d.1 = false)
  have hsplit : R.card = Rtrue.card + Rfalse.card := by
    have hunion : R = Rtrue ∪ Rfalse := by
      ext ⟨b, s⟩
      cases b <;> simp [Rtrue, Rfalse]
    have hdisj : Disjoint Rtrue Rfalse := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := (Finset.mem_filter.mp hd1).2
      have h2 := (Finset.mem_filter.mp hd2).2
      exact Bool.false_ne_true (h2.symm.trans h1)
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have htrue_le : Rtrue.card ≤ Fintype.card F ^ (2 * n - 1) := by
    have hsub : Rtrue ⊆ {true} ×ˢ ((mod3M2 F (3 * n)).filter (fun x => x.coeff ⟨0, hm⟩ = 0)) := by
      intro ⟨b, s⟩ hd
      have hd' := Finset.mem_filter.mp hd
      have hb : b = true := hd'.2
      subst hb
      rcases mem_radialProj1Sep.mp hd'.1 with ⟨⟨u, v⟩, huv, hdir⟩
      rw [Finset.mem_product, mem_mod3M2_iff, mem_mod3M1_iff] at huv
      unfold projDir1Sep at hdir
      simp only [sub_zero] at hdir
      by_cases hu : IsUnit u
      · simp [hu] at hdir
      · by_cases hv : IsUnit v
        · simp only [hu, hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hdir
          subst hdir
          rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter, mem_mod3M2_iff]
          refine ⟨rfl, ?_, ?_⟩
          · dsimp only
            rw [mul_comm u (Ring.inverse v)]
            exact sharpModule_mul_invariant 3 (ringInverse_mem_sharpSubring 3 huv.2 hv) huv.1
          · dsimp only
            have hu0 : u.coeff ⟨0, hm⟩ = 0 := by
              by_contra hne
              exact hu ((isUnit_iff_coeff_zero_ne_zero hm u).mpr hne)
            rw [mul_coeff_zero hm, hu0, zero_mul]
        · simp [hu, hv] at hdir
    calc
      Rtrue.card ≤ ({true} ×ˢ ((mod3M2 F (3 * n)).filter (fun x => x.coeff ⟨0, hm⟩ = 0))).card :=
        Finset.card_le_card hsub
      _ = Fintype.card F ^ (2 * n - 1) := by
        rw [Finset.card_product, Finset.card_singleton, one_mul, mod3M2Zero_card F hn]
  set Rnz := Rfalse.erase (false, 0)
  have hfalse_le_nz : Rfalse.card ≤ 1 + Rnz.card := by
    by_cases h0 : (false, (0 : TruncPoly F (3 * n))) ∈ Rfalse
    · dsimp only [Rnz]
      rw [Finset.card_erase_of_mem h0]
      have hpos : 1 ≤ Rfalse.card := Finset.one_le_card.mpr ⟨_, h0⟩
      omega
    · dsimp only [Rnz]
      rw [Finset.erase_eq_of_notMem h0]
      omega
  have hval_mod : ∀ d ∈ Rnz, ∃ k : Fin n, polyVal d.2 = 3 * k.1 := by
    intro ⟨b, s⟩ hd
    have hne : (b, s) ≠ (false, 0) := (Finset.mem_erase.mp hd).1
    have hdF := Finset.mem_filter.mp (Finset.mem_erase.mp hd).2
    have hb : b = false := hdF.2
    subst hb
    have hs_ne : s ≠ 0 := fun h => hne (by simp [h])
    rcases mem_radialProj1Sep.mp hdF.1 with ⟨⟨u, v⟩, huv, hdir⟩
    rw [Finset.mem_product, mem_mod3M2_iff, mem_mod3M1_iff] at huv
    unfold projDir1Sep at hdir
    simp only [sub_zero] at hdir
    by_cases hu : IsUnit u
    · simp only [hu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hdir
      have hsu : s * u = v := by
        rw [← hdir, mul_assoc, ringInverse_mul_unit_cancel hu, mul_one]
      have hu0 : polyVal u = 0 := by
        rw [polyVal_eq_iff hm]
        exact ⟨fun j hj => by omega, (isUnit_iff_coeff_zero_ne_zero hm u).mp hu⟩
      have hsm : polyVal s < 3 * n :=
        lt_of_le_of_ne (polyVal_le s) (fun h => hs_ne ((polyVal_eq_m_iff s).mp h))
      have hval_eq : polyVal v = polyVal s := by
        rw [← hsu, polyVal_mul_eq_add (by omega), hu0, add_zero]
      have hvm : polyVal v < 3 * n := by omega
      have h3dvd : 3 ∣ polyVal v := by
        by_contra hndvd
        exact coeff_polyVal_ne_zero hvm (huv.2 ⟨polyVal v, hvm⟩ hndvd)
      refine ⟨⟨polyVal s / 3, by omega⟩, ?_⟩
      dsimp only
      omega
    · by_cases hv : IsUnit v <;> simp [hu, hv] at hdir
  have hnz_le : Rnz.card ≤ ∑ k : Fin n, Fintype.card F ^ (2 * (n - k.1)) := by
    have hpart : Rnz.card = ∑ k : Fin n, (Rnz.filter (fun d => polyVal d.2 = 3 * k.1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext d
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hd => by obtain ⟨k, hk⟩ := hval_mod d hd; exact ⟨k, hd, hk⟩,
          fun ⟨_, hd, _⟩ => hd⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        have h1 := (Finset.mem_filter.mp hd1).2
        have h2 := (Finset.mem_filter.mp hd2).2
        exact hne (Fin.ext (by omega))
    rw [hpart]
    refine Finset.sum_le_sum fun k _ => ?_
    set Fk := Rnz.filter (fun d => polyVal d.2 = 3 * k.1)
    set L := 3 * (n - k.1)
    have hLpos : 0 < L := by omega
    have hshift_le : 3 * k.1 + L ≤ 3 * n := by omega
    have hinv_mem : ∀ d ∈ Fk,
        Ring.inverse (shiftDiv hshift_le d.2) ∈ mod3M2 F L := by
      intro ⟨b, s⟩ hd
      have hd1 := (Finset.mem_filter.mp hd).1
      have hval : polyVal s = 3 * k.1 := (Finset.mem_filter.mp hd).2
      have hdF := Finset.mem_filter.mp (Finset.mem_erase.mp hd1).2
      have hb : b = false := hdF.2
      subst hb
      rcases mem_radialProj1Sep.mp hdF.1 with ⟨⟨u, v⟩, huv, hdir⟩
      rw [Finset.mem_product, mem_mod3M2_iff, mem_mod3M1_iff] at huv
      unfold projDir1Sep at hdir
      simp only [sub_zero] at hdir
      by_cases hu : IsUnit u
      · simp only [hu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hdir
        have hsu : s * u = v := by
          rw [← hdir, mul_assoc, ringInverse_mul_unit_cancel hu, mul_one]
        have hs'_unit : IsUnit (shiftDiv hshift_le s) := by
          rw [isUnit_iff_coeff_zero_ne_zero hLpos]
          rw [shiftDiv_coeff]
          have hfin : (⟨3 * k.1 + 0, by omega⟩ : Fin (3 * n)) = ⟨polyVal s, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact coeff_polyVal_ne_zero (by omega)
        have hprod :
            shiftDiv hshift_le s * shiftDiv (by omega : 0 + L ≤ 3 * n) u =
              shiftDiv hshift_le v := by
          rw [← shiftDiv_mul_shiftDiv (r₁ := 3 * k.1) (r₂ := 0) (k := L) (by omega)
            (by omega : 3 * k.1 ≤ polyVal s) (Nat.zero_le _)]
          simp only [add_zero, hsu]
        have hw_mem : shiftDiv hshift_le v ∈ sharpSubring (F := F) (m := L) 3 := by
          intro j hj
          rw [shiftDiv_coeff]
          exact huv.2 ⟨3 * k.1 + j.1, by omega⟩ (by dsimp only; omega)
        have hw_unit : IsUnit (shiftDiv hshift_le v) := by
          rw [← hprod]
          refine hs'_unit.mul ?_
          rw [isUnit_iff_coeff_zero_ne_zero hLpos, shiftDiv_coeff]
          simpa using (isUnit_iff_coeff_zero_ne_zero hm u).mp hu
        have hu'_mem : shiftDiv (by omega : 0 + L ≤ 3 * n) u ∈ sharpModule (F := F) (m := L) 3 := by
          intro j hj
          rw [shiftDiv_coeff]
          exact huv.1 ⟨0 + j.1, by omega⟩ (by dsimp only; omega)
        have hinv_eq :
            Ring.inverse (shiftDiv hshift_le s) =
              shiftDiv (by omega : 0 + L ≤ 3 * n) u * Ring.inverse (shiftDiv hshift_le v) := by
          apply ringInverse_eq_of_mul_eq_one
          calc
            shiftDiv hshift_le s *
                (shiftDiv (by omega : 0 + L ≤ 3 * n) u * Ring.inverse (shiftDiv hshift_le v))
                = (shiftDiv hshift_le s * shiftDiv (by omega : 0 + L ≤ 3 * n) u) *
                    Ring.inverse (shiftDiv hshift_le v) := by rw [mul_assoc]
            _ = shiftDiv hshift_le v * Ring.inverse (shiftDiv hshift_le v) := by rw [hprod]
            _ = 1 := unit_mul_ringInverse_cancel hw_unit
        rw [mem_mod3M2_iff, hinv_eq, mul_comm]
        exact sharpModule_mul_invariant 3 (ringInverse_mem_sharpSubring 3 hw_mem hw_unit) hu'_mem
      · by_cases hv : IsUnit v <;> simp [hu, hv] at hdir
    let g : Fk → mod3M2 F L := fun d => ⟨Ring.inverse (shiftDiv hshift_le d.1.2), hinv_mem d.1 d.2⟩
    have hg_inj : Function.Injective g := by
      intro d₁ d₂ hEq
      have hinv_eq : Ring.inverse (shiftDiv hshift_le d₁.1.2) =
          Ring.inverse (shiftDiv hshift_le d₂.1.2) := congrArg Subtype.val hEq
      have hv1 : polyVal d₁.1.2 = 3 * k.1 := (Finset.mem_filter.mp d₁.2).2
      have hv2 : polyVal d₂.1.2 = 3 * k.1 := (Finset.mem_filter.mp d₂.2).2
      have hb1 : d₁.1.1 = false := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp d₁.2).1).2).2
      have hb2 : d₂.1.1 = false := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp d₂.2).1).2).2
      have hu1 : IsUnit (shiftDiv hshift_le d₁.1.2) := by
        rw [isUnit_iff_coeff_zero_ne_zero hLpos, shiftDiv_coeff]
        have hfin : (⟨3 * k.1 + 0, by omega⟩ : Fin (3 * n)) = ⟨polyVal d₁.1.2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
        exact coeff_polyVal_ne_zero (by omega)
      have hu2 : IsUnit (shiftDiv hshift_le d₂.1.2) := by
        rw [isUnit_iff_coeff_zero_ne_zero hLpos, shiftDiv_coeff]
        have hfin : (⟨3 * k.1 + 0, by omega⟩ : Fin (3 * n)) = ⟨polyVal d₂.1.2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
        exact coeff_polyVal_ne_zero (by omega)
      have hsh_eq : shiftDiv hshift_le d₁.1.2 = shiftDiv hshift_le d₂.1.2 := by
        calc
          shiftDiv hshift_le d₁.1.2
              = shiftDiv hshift_le d₁.1.2 *
                  (Ring.inverse (shiftDiv hshift_le d₂.1.2) * shiftDiv hshift_le d₂.1.2) := by
                    rw [ringInverse_mul_unit_cancel hu2, mul_one]
          _ = (shiftDiv hshift_le d₁.1.2 * Ring.inverse (shiftDiv hshift_le d₁.1.2)) *
                shiftDiv hshift_le d₂.1.2 := by rw [← hinv_eq, mul_assoc]
          _ = shiftDiv hshift_le d₂.1.2 := by rw [unit_mul_ringInverse_cancel hu1, one_mul]
      apply Subtype.ext
      apply Prod.ext
      · exact hb1.trans hb2.symm
      · ext j
        by_cases hj : j.1 < 3 * k.1
        · rw [coeff_eq_zero_of_lt_polyVal (by omega : j.1 < polyVal d₁.1.2),
            coeff_eq_zero_of_lt_polyVal (by omega : j.1 < polyVal d₂.1.2)]
        · have hc := congrArg (fun p : TruncPoly F L => p.coeff ⟨j.1 - 3 * k.1, by omega⟩) hsh_eq
          simp only [shiftDiv_coeff] at hc
          have hfin : (⟨3 * k.1 + (j.1 - 3 * k.1), by omega⟩ : Fin (3 * n)) = j :=
            Fin.ext (by dsimp only; omega)
          rwa [hfin] at hc
    have hle := Fintype.card_le_of_injective g hg_inj
    simpa [Fintype.card_coe, L, mod3M2_card] using hle
  have hsum_split :
      ∑ k : Fin n, Fintype.card F ^ (2 * (n - k.1)) =
        Fintype.card F ^ (2 * n) +
          ∑ r ∈ Finset.range (n - 1), Fintype.card F ^ (2 * (r + 1)) := by
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    refine Finset.sum_bij (fun k _ => n - k.1 - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ hEq
      have h1 : k₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk₁).1 (Fin.ext h)
      have h2 : k₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk₂).1 (Fin.ext h)
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨⟨n - 1 - r, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩, ?_⟩
      dsimp only
      omega
    · intro k hk
      have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hsub : n - k.1 - 1 + 1 = n - k.1 := by omega
      rw [hsub]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hgeom := geom_even_pow_bound (Fintype.card F) hq2 (n - 1)
  have hexp : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  rw [hexp] at hgeom
  have h2pow : 2 * Fintype.card F ^ (2 * n - 1) ≤ Fintype.card F ^ (2 * n) := by
    have hsucc : 2 * n = (2 * n - 1) + 1 := by omega
    rw [hsucc, pow_succ, mul_comm (2 : ℕ)]
    exact Nat.mul_le_mul_left _ hq2
  linarith only [hsplit, htrue_le, hfalse_le_nz, hnz_le, hsum_split, hgeom, h2pow]

/-- Constructive recursive coefficient solver for `u ∈ sharpModule 3` with `u.coeff 0 = 1`
and `lam * u ∈ sharpModule 3` whenever `lam.coeff 1 ≠ 0`. -/
private noncomputable def solveM2Coeff [Field F] {n : ℕ} (hm1 : 1 < 3 * n)
    (lam : TruncPoly F (3 * n)) : ℕ → F
  | 0 => 1
  | j + 1 =>
    if _hj : (j + 1) % 3 = 1 ∧ j + 2 < 3 * n then
      -(lam.coeff ⟨1, hm1⟩)⁻¹ *
        ∑ r : Fin (j + 1),
          lam.coeff ⟨j + 2 - r.1, by omega⟩ * solveM2Coeff hm1 lam r.1
    else 0

private lemma exists_unit_mod3M2_mul_mem [Field F] {n : ℕ} (hn : 1 ≤ n)
    (lam : TruncPoly F (3 * n)) (h1 : lam.coeff ⟨1, by omega⟩ ≠ 0) :
    ∃ u : TruncPoly F (3 * n),
      u ∈ sharpModule (F := F) (m := 3 * n) 3 ∧
      u.coeff ⟨0, by omega⟩ = 1 ∧
      lam * u ∈ sharpModule (F := F) (m := 3 * n) 3 := by
  have hm1 : 1 < 3 * n := by omega
  let u : TruncPoly F (3 * n) := ⟨fun j => solveM2Coeff hm1 lam j.1⟩
  refine ⟨u, ?_, by simp [u, solveM2Coeff], ?_⟩
  · intro j hj
    change solveM2Coeff hm1 lam j.1 = 0
    cases hval : j.1 with
    | zero => omega
    | succ k =>
      unfold solveM2Coeff
      have hnot : ¬ ((k + 1) % 3 = 1 ∧ k + 2 < 3 * n) := fun h => by omega
      simp [hnot]
  · intro k hk
    have hk2 : 2 ≤ k.1 := by omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k.1 = j + 2 := ⟨k.1 - 2, by omega⟩
    have hj_cond : (j + 1) % 3 = 1 ∧ j + 2 < 3 * n := ⟨by omega, by omega⟩
    have hmul_sum :
        (lam * u).coeff k =
          ∑ r : Fin (j + 3),
            lam.coeff ⟨j + 2 - r.1, by omega⟩ * u.coeff ⟨r.1, by omega⟩ := by
      rw [TruncPoly.mul_coeff]
      rw [Finset.sum_comm]
      have hinner :
          ∀ b : Fin (3 * n),
            (∑ a : Fin (3 * n), if a.1 + b.1 = k.1 then lam.coeff a * u.coeff b else 0) =
              if hb : b.1 ≤ j + 2 then
                lam.coeff ⟨j + 2 - b.1, by omega⟩ * u.coeff b
              else 0 := by
        intro b
        by_cases hb : b.1 ≤ j + 2
        · simp only [hb, ↓reduceDIte]
          let a₀ : Fin (3 * n) := ⟨j + 2 - b.1, by omega⟩
          rw [Finset.sum_eq_single a₀]
          · have hsum : a₀.1 + b.1 = k.1 := by dsimp [a₀]; omega
            simp [hsum, a₀]
          · intro a _ hne
            have hsum : a.1 + b.1 ≠ k.1 := by
              intro h
              exact hne (Fin.ext (by dsimp [a₀]; omega))
            simp [hsum]
          · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
        · simp only [hb, ↓reduceDIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hsum : a.1 + b.1 ≠ k.1 := by omega
          simp [hsum]
      trans ∑ b : Fin (3 * n),
            if hb : b.1 ≤ j + 2 then lam.coeff ⟨j + 2 - b.1, by omega⟩ * u.coeff b else 0
      · exact Finset.sum_congr rfl fun b _ => hinner b
      · have hfilt :
            (∑ b : Fin (3 * n),
              if hb : b.1 ≤ j + 2 then lam.coeff ⟨j + 2 - b.1, by omega⟩ * u.coeff b else 0) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin (3 * n) => b.1 ≤ j + 2),
              if hb : b.1 ≤ j + 2 then lam.coeff ⟨j + 2 - b.1, by omega⟩ * u.coeff b else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b.1 ≤ j + 2 <;> simp [hb]
        rw [hfilt]
        refine Finset.sum_bij (fun b hb => ⟨b.1, by
          have := (Finset.mem_filter.mp hb).2; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro b₁ _ b₂ _ hEq
          exact Fin.ext (Fin.mk.inj hEq)
        · intro r _
          refine ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          exact Fin.ext rfl
        · intro b hb
          have hle : b.1 ≤ j + 2 := (Finset.mem_filter.mp hb).2
          simp only [hle, ↓reduceDIte]
    rw [hmul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have htop_zero : u.coeff ⟨j + 2, by omega⟩ = 0 := by
      change solveM2Coeff hm1 lam (j + 2) = 0
      unfold solveM2Coeff
      have hnot : ¬ ((j + 2) % 3 = 1 ∧ j + 3 < 3 * n) := fun h => by omega
      simp [hnot]
    have hmid_eq :
        u.coeff ⟨j + 1, by omega⟩ =
          -(lam.coeff ⟨1, hm1⟩)⁻¹ *
            ∑ r : Fin (j + 1),
              lam.coeff ⟨j + 2 - r.1, by omega⟩ * u.coeff ⟨r.1, by omega⟩ := by
      change solveM2Coeff hm1 lam (j + 1) = _
      unfold solveM2Coeff
      simp only [hj_cond, and_self, ↓reduceDIte]
      rfl
    have hmid_idx : (⟨j + 2 - (Fin.last (j + 1)).castSucc.1, by omega⟩ : Fin (3 * n)) = ⟨1, hm1⟩ :=
      Fin.ext (by simp)
    have htop_u : u.coeff ⟨(Fin.last (j + 2)).1, by omega⟩ = 0 := htop_zero
    have hmid_u : u.coeff ⟨(Fin.last (j + 1)).castSucc.1, by omega⟩ = u.coeff ⟨j + 1, by omega⟩ := rfl
    rw [htop_u, mul_zero, add_zero, hmid_idx, hmid_u, hmid_eq]
    have hcancel :
        lam.coeff ⟨1, hm1⟩ * (-(lam.coeff ⟨1, hm1⟩)⁻¹ *
          ∑ r : Fin (j + 1), lam.coeff ⟨j + 2 - r.1, by omega⟩ * u.coeff ⟨r.1, by omega⟩) =
        -(∑ r : Fin (j + 1), lam.coeff ⟨j + 2 - r.1, by omega⟩ * u.coeff ⟨r.1, by omega⟩) := by
      rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    rw [hcancel]
    exact add_neg_cancel _

/-- Explicit finite-ring contrast on `TruncPoly F (3 * n)` (`n ≥ 1`) between `M₂ × M₁`
(dimension `1`, refuting Euclidean OSW with radial projection dimension `≤ 2/3 < 1` while
strictly exceeding `1/2`) and `M₂ × M₂` (dimension `4/3`, finite-ring Grassmann kernel
existence for every slope `lam`, and full-dimension density lower bound `(q - 1) * q^(3n - 1)`). -/
theorem module_m2m1_vs_m2m2_bounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n)).card = Fintype.card F ^ (3 * n) ∧
    Fintype.card F ^ (2 * n) ≤
      (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n))).card ∧
    (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n))).card ≤
      2 * Fintype.card F ^ (2 * n) ∧
    (mod3M2 F (3 * n) ×ˢ mod3M2 F (3 * n)).card = Fintype.card F ^ (4 * n) ∧
    (∀ lam : TruncPoly F (3 * n),
      ∃ u : TruncPoly F (3 * n),
        u ∈ sharpModule (F := F) (m := 3 * n) 3 ∧ u ≠ 0 ∧
        lam * u ∈ sharpModule (F := F) (m := 3 * n) 3) ∧
    (Fintype.card F - 1) * Fintype.card F ^ (3 * n - 1) ≤
      (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M2 F (3 * n))).card := by
  have hm : 0 < 3 * n := by omega
  have hm1 : 1 < 3 * n := by omega
  have hcard_m2m1 :
      (mod3M2 F (3 * n) ×ˢ mod3M1 F (3 * n)).card = Fintype.card F ^ (3 * n) := by
    rw [Finset.card_product, mod3M2_card, mod3M1_card, ← pow_add]
    congr 1
    omega
  have hcard_m2m2 :
      (mod3M2 F (3 * n) ×ˢ mod3M2 F (3 * n)).card = Fintype.card F ^ (4 * n) := by
    rw [Finset.card_product, mod3M2_card, ← pow_add]
    congr 1
    omega
  have hkernel :
      ∀ lam : TruncPoly F (3 * n),
        ∃ u : TruncPoly F (3 * n),
          u ∈ sharpModule (F := F) (m := 3 * n) 3 ∧ u ≠ 0 ∧
          lam * u ∈ sharpModule (F := F) (m := 3 * n) 3 := by
    intro lam
    let Φ : sharpModule (F := F) (m := 3 * n) 3 →ₗ[F] (Fin n → F) :=
      { toFun := fun u k => (lam * u.1).coeff ⟨3 * k.1 + 2, by omega⟩
        map_add' := fun x y => by
          funext k
          simp [mul_add]
        map_smul' := fun c x => by
          funext k
          simp only [SetLike.val_smul, mul_smul_comm, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank F (sharpModule (F := F) (m := 3 * n) 3) = 2 * n := by
      rw [sharpModule_finrank (by omega : 2 ≤ 3) ⟨n, rfl⟩,
        Nat.mul_div_cancel_left n (by omega)]
    have hcod : Module.finrank F (Fin n → F) = n := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Module.finrank_self, smul_eq_mul, mul_one, Fintype.card_fin]
    have hrange : Module.finrank F (LinearMap.range Φ) ≤ n :=
      (Submodule.finrank_le (LinearMap.range Φ)).trans_eq hcod
    have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker Φ) := by omega
    have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨u.1, u.2, fun h0 => hu_ne (Subtype.ext h0), fun j hj => ?_⟩
    have h0 := congrFun (LinearMap.mem_ker.mp hu_ker) ⟨j.1 / 3, by omega⟩
    have hfin : (⟨3 * (j.1 / 3) + 2, by omega⟩ : Fin (3 * n)) = j :=
      Fin.ext (by dsimp only; omega)
    rw [← hfin]
    exact h0
  have hdense :
      (Fintype.card F - 1) * Fintype.card F ^ (3 * n - 1) ≤
        (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M2 F (3 * n))).card := by
    set goodLam : Finset (TruncPoly F (3 * n)) :=
      Finset.univ.filter (fun lam : TruncPoly F (3 * n) => lam.coeff ⟨1, hm1⟩ ≠ 0)
    have hgood_card : goodLam.card = (Fintype.card F - 1) * Fintype.card F ^ (3 * n - 1) := by
      let zeroLam : Finset (TruncPoly F (3 * n)) :=
        Finset.univ.filter (fun lam : TruncPoly F (3 * n) => lam.coeff ⟨1, hm1⟩ = 0)
      have hsdiff : goodLam = Finset.univ \ zeroLam := by
        ext lam
        simp only [goodLam, zeroLam, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]
      have hsub : zeroLam ⊆ Finset.univ := Finset.subset_univ _
      have hzero_card : zeroLam.card = Fintype.card F ^ (3 * n - 1) := by
        let P : Fin (3 * n) → Prop := fun j => j ≠ ⟨1, hm1⟩
        let e : {lam : TruncPoly F (3 * n) // lam ∈ zeroLam} ≃
            coordSub (F := F) (m := 3 * n) P :=
          { toFun := fun lam => ⟨lam.1, fun j hj => by
              have hj1 : j = ⟨1, hm1⟩ := by
                by_contra hne
                exact hj hne
              rw [hj1]
              exact (Finset.mem_filter.mp lam.2).2⟩
            invFun := fun lam => ⟨lam.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lam.2 ⟨1, hm1⟩ (fun h => h rfl)⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hc : zeroLam.card = Nat.card (coordSub (F := F) (m := 3 * n) P) := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
        rw [hc, natCard_submodule_eq_pow_finrank, finrank_coordSub]
        have herase : Finset.univ.filter P = Finset.univ.erase (⟨1, hm1⟩ : Fin (3 * n)) := by
          ext j
          simp [P]
        rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      have hall : (Finset.univ : Finset (TruncPoly F (3 * n))).card =
          Fintype.card F ^ (3 * n) := by
        rw [Finset.card_univ, TruncPoly.card_truncPoly]
      have hpow : Fintype.card F ^ (3 * n) = Fintype.card F * Fintype.card F ^ (3 * n - 1) := by
        have hsucc : 3 * n = (3 * n - 1) + 1 := by omega
        conv_lhs => rw [hsucc, pow_succ, mul_comm]
      rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hall, hzero_card, hpow,
        Nat.sub_mul, one_mul]
    have hsub_dir :
        goodLam.image (fun lam => (false, lam)) ⊆
          radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M2 F (3 * n)) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨lam, hlam, rfl⟩
      have h1 : lam.coeff ⟨1, hm1⟩ ≠ 0 := (Finset.mem_filter.mp hlam).2
      obtain ⟨u, hu_mem, hu0, hlu_mem⟩ := exists_unit_mod3M2_mul_mem hn lam h1
      rw [mem_radialProj1Sep]
      refine ⟨(u, lam * u), Finset.mem_product.mpr
        ⟨(mem_mod3M2_iff u).mpr hu_mem, (mem_mod3M2_iff (lam * u)).mpr hlu_mem⟩, ?_⟩
      have hu_unit : IsUnit u := by
        rw [isUnit_iff_coeff_zero_ne_zero hm, hu0]
        exact one_ne_zero
      unfold projDir1Sep
      simp only [sub_zero, hu_unit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      rw [mul_assoc, unit_mul_ringInverse_cancel hu_unit, mul_one]
    have hinj : Function.Injective (fun lam : TruncPoly F (3 * n) => (false, lam)) :=
      fun _ _ h => (Prod.mk.inj h).2
    calc
      (Fintype.card F - 1) * Fintype.card F ^ (3 * n - 1) = goodLam.card := hgood_card.symm
      _ = (goodLam.image (fun lam => (false, lam))).card :=
          (Finset.card_image_of_injective goodLam hinj).symm
      _ ≤ (radialProj1Sep (0, 0) (mod3M2 F (3 * n) ×ˢ mod3M2 F (3 * n))).card :=
          Finset.card_le_card hsub_dir
  exact ⟨hcard_m2m1, mod3_m2_m1_radial_lower F n, mod3_m2_m1_radial_upper F hn,
    hcard_m2m2, hkernel, hdense⟩

end GrassmannAndModules

end CharpRadialABC.RadialObstructions
