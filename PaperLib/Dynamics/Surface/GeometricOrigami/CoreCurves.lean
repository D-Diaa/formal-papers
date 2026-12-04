module

public import PaperLib.Dynamics.Surface.GeometricOrigami.SquareMap
public import PaperLib.Dynamics.Surface.Polysquare
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.BicollarIntersection

/-!
# Cylinder Core Curves, Circle Parametrizations, and Transverse Bicollars on Origamis

Constructs the canonical horizontal and vertical cylinder core curves `O.horizCoreCurve hconn s`
and `O.vertCoreCurve hconn s` on the equilateral translation surface `O.Surface hconn` of a
connected finite origami `O`, establishes their circle homeomorphisms `horizCoreCurveParam` and
`vertCoreCurveParam`, proves they are simple closed curves, and constructs canonical transverse
bicollars `horizBicollar` and `vertBicollar` with strip and interior-band characterizations.

## Main declarations

- `Dynamics.Origami.horizCoreCurve`, `Dynamics.Origami.vertCoreCurve`,
  `Dynamics.Origami.mem_horizCoreCurve_iff`, `Dynamics.Origami.mem_vertCoreCurve_iff`:
  midline horizontal and vertical cylinder core curves on `O.Surface hconn`.
- `Dynamics.Origami.horizCoreCurveParam`, `Dynamics.Origami.vertCoreCurveParam`,
  `Dynamics.Origami.horizCoreCurveParam_one`, `Dynamics.Origami.vertCoreCurveParam_one`,
  `Dynamics.Origami.horizCoreCurveParam_unitToCircle_of_strip`,
  `Dynamics.Origami.vertCoreCurveParam_unitToCircle_of_strip`:
  circle homeomorphisms `Circle ≃ₜ O.horizCoreCurve hconn s` and
  `Circle ≃ₜ O.vertCoreCurve hconn s` and strip evaluation formulas.
- `Dynamics.Origami.horizBicollar`, `Dynamics.Origami.vertBicollar`,
  `Dynamics.Origami.mem_horizBicollar_interior_iff`,
  `Dynamics.Origami.mem_vertBicollar_interior_iff`,
  `Dynamics.Origami.horizBicollar_apply_squareMap`,
  `Dynamics.Origami.vertBicollar_apply_squareMap`:
  canonical transverse bicollars around horizontal and vertical core curves.
-/

public section

open Complex Real Set Topology
open scoped unitInterval

namespace Dynamics
namespace Origami

/-! ### 1. Shared Strip-Continuity, Circle-Interval, and Permutation Helpers -/

section Helpers

private noncomputable def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma halfUnit_mem_open : 0 < (halfUnit : ℝ) ∧ (halfUnit : ℝ) < 1 := by
  norm_num [halfUnit]

private noncomputable def quarterPlusHalf (r : I) : I :=
  ⟨1 / 4 + (r : ℝ) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩

private lemma quarterPlusHalf_half : quarterPlusHalf halfUnit = halfUnit := by
  ext; norm_num [quarterPlusHalf, halfUnit]

private lemma quarterPlusHalf_mem_open (r : I) :
    0 < (quarterPlusHalf r : ℝ) ∧ (quarterPlusHalf r : ℝ) < 1 := by
  dsimp [quarterPlusHalf]; constructor <;> linarith [r.2.1, r.2.2]

private lemma quarterPlusHalf_mem_inner (r : I) (hr : 0 < (r : ℝ) ∧ (r : ℝ) < 1) :
    1 / 4 < (quarterPlusHalf r : ℝ) ∧ (quarterPlusHalf r : ℝ) < 3 / 4 := by
  dsimp [quarterPlusHalf]; constructor <;> linarith [hr.1, hr.2]

private lemma quarterPlusHalf_injective : Function.Injective quarterPlusHalf := fun r₁ r₂ h ↦ by
  ext; have h' := congrArg Subtype.val h; dsimp [quarterPlusHalf] at h'; linarith

private lemma continuous_of_strips {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (L : ℕ) (_hL : 0 < L) (f : I × X → Y)
    (strip : ℕ → Set (I × X)) (hclosed : ∀ k, IsClosed (strip k))
    (hcover : ∀ p : I × X, ∃ k < L, p ∈ strip k)
    (hcont : ∀ k < L, ContinuousOn f (strip k)) : Continuous f := by
  have hind : ∀ n ≤ L, ContinuousOn f (⋃ k ∈ Finset.range n, strip k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : n ≤ L := Nat.le_of_succ_le hn
      have hrew : (⋃ k ∈ Finset.range (n + 1), strip k) =
          (⋃ k ∈ Finset.range n, strip k) ∪ strip n := by
        ext p; simp only [mem_iUnion, Finset.mem_range, mem_union, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨k, hk | rfl, hp⟩
          · exact Or.inl ⟨k, hk, hp⟩
          · exact Or.inr hp
        · rintro (⟨k, hk, hp⟩ | hp)
          · exact ⟨k, Or.inl hk, hp⟩
          · exact ⟨n, Or.inr rfl, hp⟩
      rw [hrew]
      refine (ih hsub).union_of_isClosed (hcont n hn) ?_ (hclosed n)
      exact isClosed_biUnion_finset fun k _ ↦ hclosed k
  have huniv : (⋃ k ∈ Finset.range L, strip k) = Set.univ := by
    ext p; simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
    obtain ⟨k, hk, hp⟩ := hcover p
    exact ⟨k, hk, hp⟩
  exact continuousOn_univ.mp (huniv ▸ hind L le_rfl)

private lemma circle_exp_two_pi_eq_of_mem_quarter {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 1 / 4 < y ∧ y < 3 / 4)
    (h : Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y)) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by
      exact_mod_cast (by nlinarith [hx.1, hx.2, hy.1, hy.2] : (-1 : ℝ) < m)
    have h2 : m < (1 : ℤ) := by
      exact_mod_cast (by nlinarith [hx.1, hx.2, hy.1, hy.2] : (m : ℝ) < 1)
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  exact mul_left_cancel₀ hpi.ne' hm

private lemma nat_pow_eq_of_lt_minimalPeriod {Sq : Type*} (τ : Equiv.Perm Sq) (s : Sq)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < Function.minimalPeriod τ s) (hk₂ : k₂ < Function.minimalPeriod τ s)
    (heq : (τ ^ k₁) s = (τ ^ k₂) s) : k₁ = k₂ := by
  have h : (τ ^ (k₁ : ℤ)) s = (τ ^ (k₂ : ℤ)) s := by simpa using heq
  rw [τ.zpow_eq_zpow_iff_minimalPeriod_dvd] at h
  have h1 : (Function.minimalPeriod τ s : ℤ) > 0 := by omega
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk₁),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk₂)] at hmod
  omega

private lemma exists_unitToCircle_lt_one (z : Circle) :
    ∃ t : I, (t : ℝ) < 1 ∧ TauCeti.unitToCircle t = z := by
  obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective z
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · refine ⟨0, by norm_num, ?_⟩
    have ht1' : t = 1 := Subtype.ext ht1
    rw [TauCeti.unitToCircle_zero, ← ht, ht1', TauCeti.unitToCircle_one]
  · exact ⟨t, ht1, ht⟩

private lemma exists_nat_lt_minimalPeriod_of_sameCycle {Sq : Type*} [Finite Sq]
    (τ : Equiv.Perm Sq) {s s' : Sq} (h : τ.SameCycle s s') :
    ∃ k < Function.minimalPeriod τ s, (τ ^ k) s = s' := by
  obtain ⟨m, rfl⟩ := h
  set d := Function.minimalPeriod τ s
  have hd : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts s)
  have hm0 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by positivity)
  have hmlt : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m (by positivity)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm0
  refine ⟨k, by omega, ?_⟩
  rw [← zpow_natCast, ← hk, τ.zpow_eq_zpow_iff_minimalPeriod_dvd]
  exact ⟨-(m / (d : ℤ)), by linarith [Int.mul_ediv_add_emod m (d : ℤ)]⟩

end Helpers

/-! ### 2. Horizontal and Vertical Core Curves, Parametrizations, and Bicollars -/

section CoreCurvesAndBicollars

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

/-- Canonical midline horizontal core curve of square `s` on `O.Surface hconn`, sweeping across the
horizontal street `O.horizStreet s` at vertical coordinate `1 / 2`. -/
@[expose] def horizCoreCurve (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Set (O.Surface hconn) :=
  {p | ∃ s' ∈ O.horizStreet s, ∃ u : I,
    O.squareMap hconn s' (u, ⟨1 / 2, by norm_num, by norm_num⟩) = p}

/-- Definitional unfolding of `O.horizCoreCurve`. -/
lemma horizCoreCurve_def (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.horizCoreCurve hconn s =
      {p | ∃ s' ∈ O.horizStreet s, ∃ u : I,
        O.squareMap hconn s' (u, ⟨1 / 2, by norm_num, by norm_num⟩) = p} := rfl

/-- Membership characterization for `O.horizCoreCurve`. -/
@[simp, grind =]
lemma mem_horizCoreCurve_iff (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (p : O.Surface hconn) :
    p ∈ O.horizCoreCurve hconn s ↔
      ∃ s' ∈ O.horizStreet s, ∃ u : I,
        O.squareMap hconn s' (u, ⟨1 / 2, by norm_num, by norm_num⟩) = p := Iff.rfl

/-- Canonical midline vertical core curve of square `s` on `O.Surface hconn`, sweeping across the
vertical street `O.vertStreet s` at horizontal coordinate `1 / 2`. -/
@[expose] def vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Set (O.Surface hconn) :=
  {p | ∃ s' ∈ O.vertStreet s, ∃ v : I,
    O.squareMap hconn s' (⟨1 / 2, by norm_num, by norm_num⟩, v) = p}

/-- Definitional unfolding of `O.vertCoreCurve`. -/
lemma vertCoreCurve_def (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.vertCoreCurve hconn s =
      {p | ∃ s' ∈ O.vertStreet s, ∃ v : I,
        O.squareMap hconn s' (⟨1 / 2, by norm_num, by norm_num⟩, v) = p} := rfl

/-- Membership characterization for `O.vertCoreCurve`. -/
@[simp, grind =]
lemma mem_vertCoreCurve_iff (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (p : O.Surface hconn) :
    p ∈ O.vertCoreCurve hconn s ↔
      ∃ s' ∈ O.vertStreet s, ∃ v : I,
        O.squareMap hconn s' (⟨1 / 2, by norm_num, by norm_num⟩, v) = p := Iff.rfl

private lemma squareMap_congr_fst (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} (hs : s₁ = s₂) {u₁ u₂ : I} (hu : (u₁ : ℝ) = u₂) (v : I) :
    O.squareMap hconn s₁ (u₁, v) = O.squareMap hconn s₂ (u₂, v) := by
  subst hs; rw [Subtype.ext hu]

private lemma squareMap_congr_snd (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} (hs : s₁ = s₂) (u : I) {v₁ v₂ : I} (hv : (v₁ : ℝ) = v₂) :
    O.squareMap hconn s₁ (u, v₁) = O.squareMap hconn s₂ (u, v₂) := by
  subst hs; rw [Subtype.ext hv]

private lemma strip_coord_bounds {L : ℕ} (k : ℕ) {t : I}
    (hk1 : (k : ℝ) ≤ (L : ℝ) * t) (hk2 : (L : ℝ) * t ≤ k + 1) :
    0 ≤ (L : ℝ) * t - k ∧ (L : ℝ) * t - k ≤ 1 :=
  ⟨by linarith, by linarith⟩

private noncomputable def horizBandRaw (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (t v : I) : O.Surface hconn :=
  let L := O.horizStreetLength s
  if ht : (t : ℝ) = 1 then O.squareMap hconn s (0, v)
  else
    let k := Nat.floor ((L : ℝ) * t)
    O.squareMap hconn ((O.σa ^ k) s)
      (⟨(L : ℝ) * t - k,
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) t.2.1)),
        by have hlt : (L : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _; linarith⟩, v)

private lemma horizBandRaw_eq_of_strip (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {k : ℕ} (hkL : k < O.horizStreetLength s) {t v : I}
    (hlo : (k : ℝ) ≤ (O.horizStreetLength s : ℝ) * t)
    (hhi : (O.horizStreetLength s : ℝ) * t ≤ k + 1) :
    horizBandRaw O hconn s t v =
      O.squareMap hconn ((O.σa ^ k) s)
        (⟨(O.horizStreetLength s : ℝ) * t - k, strip_coord_bounds k hlo hhi⟩, v) := by
  set L := O.horizStreetLength s
  have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
  rcases eq_or_lt_of_le hhi with heq | hlt
  · have hstep : ((L : ℝ) * t - k : ℝ) = 1 := by linarith
    have h1 : (⟨(L : ℝ) * t - k, strip_coord_bounds k hlo hhi⟩ : I) = 1 := Subtype.ext hstep
    rw [h1, O.squareMap_one_right hconn ((O.σa ^ k) s) v]
    have hpow : O.σa ((O.σa ^ k) s) = (O.σa ^ (k + 1)) s := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow]
    rcases Nat.lt_or_eq_of_le hkL with hk' | hk'
    · by_cases ht1 : (t : ℝ) = 1
      · exfalso; rw [ht1, mul_one] at heq
        have heqnat : L = k + 1 := by exact_mod_cast heq
        omega
      · dsimp only [horizBandRaw]
        simp only [ht1, ↓reduceDIte]
        have hfl : Nat.floor ((L : ℝ) * t) = k + 1 := by
          rw [heq]; exact_mod_cast Nat.floor_natCast (k + 1)
        exact squareMap_congr_fst O hconn (by rw [hfl])
          (by dsimp only; rw [hfl, heq]; push_cast; ring) v
    · have hk1 : k + 1 = L := by omega
      have ht1 : (t : ℝ) = 1 := by
        have : (L : ℝ) * t = L := by linarith [show (k : ℝ) + 1 = L by exact_mod_cast hk1]
        exact mul_left_cancel₀ hLpos.ne' (by linarith)
      dsimp only [horizBandRaw]
      simp only [ht1, ↓reduceDIte, hk1, show (O.σa ^ L) s = s from O.σa.pow_minimalPeriod s]
  · have ht1 : (t : ℝ) ≠ 1 := by
      intro h; rw [h, mul_one] at hlt
      have : (k : ℝ) + 1 ≤ L := by exact_mod_cast hkL
      linarith
    dsimp only [horizBandRaw]
    simp only [ht1, ↓reduceDIte]
    have hfl : Nat.floor ((L : ℝ) * t) = k :=
      Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg L) t.2.1) |>.mpr ⟨hlo, hlt⟩
    exact squareMap_congr_fst O hconn (by rw [hfl]) (by dsimp only; rw [hfl]) v

private lemma continuous_horizBandRaw (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Continuous (fun p : I × I ↦ horizBandRaw O hconn s p.1 p.2) := by
  set L := O.horizStreetLength s
  refine continuous_of_strips L (O.horizStreetLength_pos s) _
    (fun k ↦ {p : I × I | (k : ℝ) ≤ L * p.1 ∧ (L : ℝ) * p.1 ≤ k + 1})
    (fun k ↦ (isClosed_le continuous_const (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).inter
      (isClosed_le (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
        continuous_const))
    (fun ⟨t, v⟩ ↦ ?_) (fun k hk ↦ ?_)
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · refine ⟨L - 1, Nat.sub_lt (O.horizStreetLength_pos s) one_pos, ?_⟩
      have hL1 : 1 ≤ L := O.horizStreetLength_pos s
      simp only [mem_ofPred_eq, ht1, mul_one, Nat.cast_sub hL1, Nat.cast_one]
      constructor <;> linarith
    · set k := Nat.floor ((L : ℝ) * t)
      have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
      have hkL : k < L := (Nat.floor_lt (mul_nonneg hLpos.le t.2.1)).mpr (by nlinarith)
      exact ⟨k, hkL, Nat.floor_le (mul_nonneg hLpos.le t.2.1), (Nat.lt_floor_add_one _).le⟩
  · let g : {p : I × I | (k : ℝ) ≤ L * p.1 ∧ (L : ℝ) * p.1 ≤ k + 1} → O.Surface hconn :=
      fun p ↦ O.squareMap hconn ((O.σa ^ k) s)
        (⟨(L : ℝ) * p.1.1 - k, strip_coord_bounds k p.2.1 p.2.2⟩, p.1.2)
    have hg : Continuous g := (O.squareMap hconn ((O.σa ^ k) s)).continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk (continuous_snd.comp continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr fun ⟨⟨t, v⟩, hp⟩ ↦ (horizBandRaw_eq_of_strip O hconn s hk hp.1 hp.2).symm

private noncomputable def horizPath (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (v : I) :
    Path (O.squareMap hconn s (0, v)) (O.squareMap hconn s (0, v)) where
  toFun t := horizBandRaw O hconn s t v
  continuous_toFun :=
    (continuous_horizBandRaw O hconn s).comp (continuous_id.prodMk continuous_const)
  source' := by
    have h := horizBandRaw_eq_of_strip O hconn s (O.horizStreetLength_pos s) (t := 0) (v := v)
      (by simp) (by simp)
    exact h.trans (squareMap_congr_fst O hconn (by simp) (by simp) v)
  target' := by dsimp [horizBandRaw]; simp

private noncomputable def horizBandCircle (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    C(Circle × I, O.Surface hconn) where
  toFun p := (horizPath O hconn s p.2).toCircle p.1
  continuous_toFun := by
    let q : I × I → Circle × I := fun p ↦ (TauCeti.unitToCircle p.1, p.2)
    have hq_cont : Continuous q := TauCeti.unitToCircle.continuous.prodMap continuous_id
    have hq_surj : Function.Surjective q := fun ⟨z, v⟩ ↦ by
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective z
      exact ⟨(t, v), Prod.ext ht rfl⟩
    have hq_quot : Topology.IsQuotientMap q :=
      (hq_cont.isClosedMap).isQuotientMap hq_cont hq_surj
    rw [hq_quot.continuous_iff]
    refine (continuous_horizBandRaw O hconn s).congr fun ⟨t, v⟩ ↦ ?_
    change horizBandRaw O hconn s t v = (horizPath O hconn s v).toCircle (TauCeti.unitToCircle t)
    rw [Path.toCircle_unitToCircle]; rfl

private lemma horizBandCircle_unitToCircle (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (t v : I) :
    horizBandCircle O hconn s (TauCeti.unitToCircle t, v) = horizBandRaw O hconn s t v := by
  change (horizPath O hconn s v).toCircle (TauCeti.unitToCircle t) = _
  rw [Path.toCircle_unitToCircle]; rfl

private lemma horizBandCircle_injective_aux (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {z₁ z₂ : Circle} {v₁ v₂ : I} (hv₁ : 0 < (v₁ : ℝ) ∧ (v₁ : ℝ) < 1)
    (hv₂ : 0 < (v₂ : ℝ) ∧ (v₂ : ℝ) < 1)
    (heq : horizBandCircle O hconn s (z₁, v₁) = horizBandCircle O hconn s (z₂, v₂)) :
    z₁ = z₂ ∧ v₁ = v₂ := by
  set L := O.horizStreetLength s
  have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
  obtain ⟨t₁, ht₁, rfl⟩ := exists_unitToCircle_lt_one z₁
  obtain ⟨t₂, ht₂, rfl⟩ := exists_unitToCircle_lt_one z₂
  set k₁ := Nat.floor ((L : ℝ) * t₁)
  set k₂ := Nat.floor ((L : ℝ) * t₂)
  have hk₁L : k₁ < L := (Nat.floor_lt (mul_nonneg hLpos.le t₁.2.1)).mpr (by nlinarith)
  have hk₂L : k₂ < L := (Nat.floor_lt (mul_nonneg hLpos.le t₂.2.1)).mpr (by nlinarith)
  have hlo₁ : (k₁ : ℝ) ≤ (L : ℝ) * t₁ := Nat.floor_le (mul_nonneg hLpos.le t₁.2.1)
  have hhi₁ : (L : ℝ) * t₁ < k₁ + 1 := Nat.lt_floor_add_one _
  have hlo₂ : (k₂ : ℝ) ≤ (L : ℝ) * t₂ := Nat.floor_le (mul_nonneg hLpos.le t₂.2.1)
  have hhi₂ : (L : ℝ) * t₂ < k₂ + 1 := Nat.lt_floor_add_one _
  rw [horizBandCircle_unitToCircle, horizBandCircle_unitToCircle,
    horizBandRaw_eq_of_strip O hconn s hk₁L hlo₁ hhi₁.le,
    horizBandRaw_eq_of_strip O hconn s hk₂L hlo₂ hhi₂.le] at heq
  have hres := O.squareMap_eq_of_mem_horizBand hconn
    (hu₁ := ⟨by dsimp; linarith, by dsimp; linarith⟩) hv₁
    (hu₂ := ⟨by dsimp; linarith, by dsimp; linarith⟩) hv₂ heq
  have hk12 : k₁ = k₂ := nat_pow_eq_of_lt_minimalPeriod O.σa s hk₁L hk₂L hres.1
  have hu12 : (L : ℝ) * t₁ - k₁ = (L : ℝ) * t₂ - k₂ := congrArg Subtype.val hres.2.1
  have ht_eq : t₁ = t₂ := Subtype.ext <| mul_left_cancel₀ hLpos.ne' <| by
    have hk' : (k₁ : ℝ) = k₂ := by exact_mod_cast hk12
    linarith
  exact ⟨congrArg TauCeti.unitToCircle ht_eq, hres.2.2⟩

private lemma horizBandCircle_mem_coreCurve (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (z : Circle) : horizBandCircle O hconn s (z, halfUnit) ∈ O.horizCoreCurve hconn s := by
  set L := O.horizStreetLength s
  have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
  obtain ⟨t, ht, rfl⟩ := exists_unitToCircle_lt_one z
  set k := Nat.floor ((L : ℝ) * t)
  have hkL : k < L := (Nat.floor_lt (mul_nonneg hLpos.le t.2.1)).mpr (by nlinarith)
  rw [horizBandCircle_unitToCircle, horizBandRaw_eq_of_strip O hconn s hkL
    (Nat.floor_le (mul_nonneg hLpos.le t.2.1)) (Nat.lt_floor_add_one _).le]
  exact ⟨(O.σa ^ k) s, ⟨(k : ℤ), by simp⟩, _, rfl⟩

/-- Canonical circle homeomorphism `Circle ≃ₜ O.horizCoreCurve hconn s` parametrizing the
horizontal core curve of `s`. -/
noncomputable def horizCoreCurveParam (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Circle ≃ₜ O.horizCoreCurve hconn s := by
  let f : C(Circle, O.horizCoreCurve hconn s) :=
    ⟨fun z ↦ ⟨horizBandCircle O hconn s (z, halfUnit), horizBandCircle_mem_coreCurve O hconn s z⟩,
      Continuous.subtype_mk ((horizBandCircle O hconn s).continuous.comp
        (continuous_id.prodMk continuous_const)) _⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro z₁ z₂ h
      exact (horizBandCircle_injective_aux O hconn s
        halfUnit_mem_open halfUnit_mem_open (congrArg Subtype.val h)).1
    · rintro ⟨p, s', hs', u, rfl⟩
      set L := O.horizStreetLength s
      have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
      obtain ⟨k, hkL, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σa hs'
      let t : I := ⟨((k : ℝ) + u) / L,
        div_nonneg (add_nonneg (Nat.cast_nonneg k) u.2.1) hLpos.le,
        (div_le_one hLpos).mpr (by
          have : (k : ℝ) + 1 ≤ L := by exact_mod_cast hkL
          linarith [u.2.2])⟩
      refine ⟨TauCeti.unitToCircle t, Subtype.ext ?_⟩
      change horizBandCircle O hconn s (TauCeti.unitToCircle t, halfUnit) = _
      rw [horizBandCircle_unitToCircle]
      have hmul : (L : ℝ) * t = k + u := by dsimp [t]; field_simp [hLpos.ne']
      rw [horizBandRaw_eq_of_strip O hconn s hkL (by linarith [u.2.1]) (by linarith [u.2.2])]
      exact squareMap_congr_fst O hconn rfl (by dsimp only; linarith) halfUnit
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) f.continuous

/-- Endpoint evaluation of `O.horizCoreCurveParam hconn s` at `1 : Circle`. -/
@[simp, grind =]
lemma horizCoreCurveParam_one (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    (O.horizCoreCurveParam hconn s 1 : O.Surface hconn) =
      O.squareMap hconn s (0, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [← TauCeti.unitToCircle_one]
  change horizBandCircle O hconn s (TauCeti.unitToCircle 1, halfUnit) =
    O.squareMap hconn s (0, halfUnit)
  rw [horizBandCircle_unitToCircle]
  dsimp only [horizBandRaw]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Strip evaluation of `O.horizCoreCurveParam hconn s` at `TauCeti.unitToCircle t` on the `k`-th
square along `O.horizStreet s`. -/
lemma horizCoreCurveParam_unitToCircle_of_strip (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {k : ℕ} (hk : k < O.horizStreetLength s) {t : I}
    (hlo : (k : ℝ) ≤ (O.horizStreetLength s : ℝ) * t)
    (hhi : (O.horizStreetLength s : ℝ) * t ≤ k + 1) :
    (O.horizCoreCurveParam hconn s (TauCeti.unitToCircle t) : O.Surface hconn) =
      O.squareMap hconn ((O.σa ^ k) s)
        (⟨(O.horizStreetLength s : ℝ) * t - k, sub_nonneg.mpr hlo, by linarith⟩,
          ⟨1 / 2, by norm_num, by norm_num⟩) := by
  change horizBandCircle O hconn s (TauCeti.unitToCircle t, halfUnit) = _
  rw [horizBandCircle_unitToCircle, horizBandRaw_eq_of_strip O hconn s hk hlo hhi]
  rfl

/-- `O.horizCoreCurve hconn s` is a simple closed curve in `O.Surface hconn`. -/
lemma horizCoreCurve_isSimpleClosedCurve (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    TopologicalSpace.IsSimpleClosedCurve (O.horizCoreCurve hconn s) :=
  ⟨O.horizCoreCurveParam hconn s⟩

private lemma horizBicollar_band_eq (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    (fun p : O.horizCoreCurve hconn s × I ↦
        horizBandCircle O hconn s
          ((O.horizCoreCurveParam hconn s).symm p.1, quarterPlusHalf p.2)) ''
      (Set.univ ×ˢ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 1}) =
      {p : O.Surface hconn | ∃ s' ∈ O.horizStreet s, ∃ u v : I,
        (1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p} := by
  ext p; constructor
  · rintro ⟨⟨c, r⟩, ⟨_, hr⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (O.horizCoreCurveParam hconn s).surjective c
    dsimp only
    rw [Homeomorph.symm_apply_apply]
    set L := O.horizStreetLength s
    have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
    obtain ⟨t, ht, rfl⟩ := exists_unitToCircle_lt_one z
    set k := Nat.floor ((L : ℝ) * t)
    have hkL : k < L := (Nat.floor_lt (mul_nonneg hLpos.le t.2.1)).mpr (by nlinarith)
    rw [horizBandCircle_unitToCircle, horizBandRaw_eq_of_strip O hconn s hkL
      (Nat.floor_le (mul_nonneg hLpos.le t.2.1)) (Nat.lt_floor_add_one _).le]
    exact ⟨(O.σa ^ k) s, ⟨(k : ℤ), by simp⟩, _, quarterPlusHalf r,
      quarterPlusHalf_mem_inner r hr, rfl⟩
  · rintro ⟨s', hs', u, v, hv, rfl⟩
    set L := O.horizStreetLength s
    have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
    obtain ⟨k, hkL, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σa hs'
    let t : I := ⟨((k : ℝ) + u) / L,
      div_nonneg (add_nonneg (Nat.cast_nonneg k) u.2.1) hLpos.le,
      (div_le_one hLpos).mpr (by
        have : (k : ℝ) + 1 ≤ L := by exact_mod_cast hkL
        linarith [u.2.2])⟩
    let r : I := ⟨2 * (v : ℝ) - 1 / 2, by linarith [hv.1], by linarith [hv.2]⟩
    refine ⟨(O.horizCoreCurveParam hconn s (TauCeti.unitToCircle t), r),
      ⟨mem_univ _, ⟨by dsimp [r]; linarith [hv.1], by dsimp [r]; linarith [hv.2]⟩⟩, ?_⟩
    dsimp only
    rw [Homeomorph.symm_apply_apply, horizBandCircle_unitToCircle]
    have hmul : (L : ℝ) * t = k + u := by dsimp [t]; field_simp [hLpos.ne']
    rw [horizBandRaw_eq_of_strip O hconn s hkL (by linarith [u.2.1]) (by linarith [u.2.2])]
    have hrq : quarterPlusHalf r = v := by ext; dsimp [quarterPlusHalf, r]; ring
    rw [hrq]
    exact squareMap_congr_fst O hconn rfl (by dsimp only; linarith) v

/-- Canonical transverse bicollar `TopologicalSpace.TransverseBicollar (O.horizCoreCurve hconn s)`
covering the vertical neighborhood `v ∈ [1 / 4, 3 / 4]` around `O.horizCoreCurve hconn s`. -/
noncomputable def horizBicollar (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    TopologicalSpace.TransverseBicollar (O.horizCoreCurve hconn s) :=
  TopologicalSpace.TransverseBicollar.ofInjective
    (horizCoreCurve_isSimpleClosedCurve O hconn s).isCompact
    ((horizBandCircle O hconn s).comp
      (ContinuousMap.prodMap
        ((O.horizCoreCurveParam hconn s).symm : C(O.horizCoreCurve hconn s, Circle))
        ⟨quarterPlusHalf, Continuous.subtype_mk (by fun_prop) _⟩))
    (fun ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ h ↦ by
      have h' := horizBandCircle_injective_aux O hconn s
        (quarterPlusHalf_mem_open r₁) (quarterPlusHalf_mem_open r₂) h
      exact Prod.ext ((O.horizCoreCurveParam hconn s).symm.injective h'.1)
        (quarterPlusHalf_injective h'.2))
    (by
      change IsOpen ((fun p : O.horizCoreCurve hconn s × I ↦
          horizBandCircle O hconn s
            ((O.horizCoreCurveParam hconn s).symm p.1, quarterPlusHalf p.2)) ''
        (Set.univ ×ˢ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 1}))
      rw [horizBicollar_band_eq, O.isOpen_surface_iff_preimage_squareMap]
      intro s''
      by_cases hs'' : s'' ∈ O.horizStreet s
      · have hpre : O.squareMap hconn s'' ⁻¹'
            {p : O.Surface hconn | ∃ s' ∈ O.horizStreet s, ∃ u v : I,
              (1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p} =
            Set.univ ×ˢ {v : I | 1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4} := by
          ext ⟨u'', v''⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, true_and]
          constructor
          · rintro ⟨s', _, u', v', hv', heq⟩
            have hvc : Circle.exp (2 * Real.pi * (v'' : ℝ)) = Circle.exp (2 * Real.pi * v') := by
              simpa [O.vertCircleProj_squareMap] using congrArg (O.vertCircleProj hconn) heq.symm
            rw [circle_exp_two_pi_eq_of_mem_quarter v''.2 hv' hvc]; exact hv'
          · intro hv''; exact ⟨s'', hs'', u'', v'', hv'', rfl⟩
        rw [hpre]
        exact isOpen_univ.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const))
      · have hpre : O.squareMap hconn s'' ⁻¹'
            {p : O.Surface hconn | ∃ s' ∈ O.horizStreet s, ∃ u v : I,
              (1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p} = ∅ := by
          ext ⟨u'', v''⟩; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨s', hs', u', v', hv', heq⟩
          have hv_eq : (v'' : ℝ) = v' := circle_exp_two_pi_eq_of_mem_quarter v''.2 hv' <| by
            simpa [O.vertCircleProj_squareMap] using congrArg (O.vertCircleProj hconn) heq.symm
          have hv'' : 0 < (v'' : ℝ) ∧ (v'' : ℝ) < 1 :=
            ⟨by linarith [hv_eq, hv'.1], by linarith [hv_eq, hv'.2]⟩
          have hv'_open : 0 < (v' : ℝ) ∧ (v' : ℝ) < 1 :=
            ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
          have shift : ∀ (s₀ : Sq) (u₀ v₀ : I),
              ∃ s₀' : Sq, ∃ u₀' : I, (0 ≤ (u₀' : ℝ) ∧ (u₀' : ℝ) < 1) ∧
                (s₀' ∈ O.horizStreet s ↔ s₀ ∈ O.horizStreet s) ∧
                O.squareMap hconn s₀ (u₀, v₀) = O.squareMap hconn s₀' (u₀', v₀) := fun s₀ u₀ v₀ ↦ by
            rcases eq_or_lt_of_le u₀.2.2 with hu1 | hu1
            · refine ⟨O.σa s₀, 0, ⟨le_rfl, zero_lt_one⟩, ?_, ?_⟩
              · simp only [mem_horizStreet_iff]
                exact ⟨fun h ↦ h.trans ⟨-1, by simp⟩, fun h ↦ h.trans ⟨1, by simp⟩⟩
              · have hu1' : u₀ = 1 := Subtype.ext hu1
                rw [hu1', O.squareMap_one_right]
            · exact ⟨s₀, u₀, ⟨u₀.2.1, hu1⟩, Iff.rfl, rfl⟩
          obtain ⟨s₁', u₁', hu₁', hs₁', heq₁⟩ := shift s'' u'' v''
          obtain ⟨s₂', u₂', hu₂', hs₂', heq₂⟩ := shift s' u' v'
          have hmem := (O.squareMap_eq_of_mem_horizBand hconn hu₁' hv'' hu₂' hv'_open
            (heq₁.symm.trans (heq.symm.trans heq₂))).1
          exact hs'' (hs₁'.mp (hmem ▸ hs₂'.mpr hs'))
        rw [hpre]; exact isOpen_empty)
    (fun c ↦ by
      obtain ⟨z, rfl⟩ := (O.horizCoreCurveParam hconn s).surjective c
      change horizBandCircle O hconn s ((O.horizCoreCurveParam hconn s).symm
        (O.horizCoreCurveParam hconn s z), quarterPlusHalf halfUnit) = _
      rw [Homeomorph.symm_apply_apply, quarterPlusHalf_half]
      rfl)

/-- Characterization of the open interior band `(O.horizBicollar hconn s).interior`. -/
lemma mem_horizBicollar_interior_iff (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (p : O.Surface hconn) :
    p ∈ (O.horizBicollar hconn s).interior ↔
      ∃ s' ∈ O.horizStreet s, ∃ u v : I,
        (1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p := by
  change p ∈ (fun q : O.horizCoreCurve hconn s × I ↦
      horizBandCircle O hconn s
        ((O.horizCoreCurveParam hconn s).symm q.1, quarterPlusHalf q.2)) ''
    (Set.univ ×ˢ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 1}) ↔ _
  rw [horizBicollar_band_eq]
  exact Iff.rfl

/-- Evaluating `O.horizBicollar hconn s₁` on a square `(s', u, r)` along `O.horizStreet s₁`
recovers `O.squareMap hconn s' (u, 1 / 4 + r / 2)`. -/
theorem horizBicollar_apply_squareMap (O : Origami Sq) (hconn : O.IsConnected) (s₁ s' : Sq)
    (hs' : s' ∈ O.horizStreet s₁) (u r : I) :
    (O.horizBicollar hconn s₁)
        (⟨O.squareMap hconn s' (u, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨s', hs', u, rfl⟩⟩, r) =
      O.squareMap hconn s'
        (u, ⟨1 / 4 + (r : ℝ) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩) := by
  set L := O.horizStreetLength s₁
  have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s₁
  obtain ⟨k, hkL, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σa hs'
  let t : I := ⟨((k : ℝ) + u) / L,
    div_nonneg (add_nonneg (Nat.cast_nonneg k) u.2.1) hLpos.le,
    (div_le_one hLpos).mpr (by
      have hk' : (k : ℝ) + 1 ≤ L := by exact_mod_cast hkL
      linarith [u.2.2])⟩
  have hmul : (L : ℝ) * t = k + u := by dsimp [t]; field_simp [hLpos.ne']
  have hc_eq : (O.horizCoreCurveParam hconn s₁ (TauCeti.unitToCircle t) : O.Surface hconn) =
      O.squareMap hconn ((O.σa ^ k) s₁) (u, ⟨1 / 2, by norm_num, by norm_num⟩) := by
    rw [O.horizCoreCurveParam_unitToCircle_of_strip hconn s₁ hkL
      (by linarith [u.2.1]) (by linarith [u.2.2])]
    exact squareMap_congr_fst O hconn rfl (by dsimp only; linarith) _
  have hc_sub : O.horizCoreCurveParam hconn s₁ (TauCeti.unitToCircle t) =
      ⟨O.squareMap hconn ((O.σa ^ k) s₁) (u, ⟨1 / 2, by norm_num, by norm_num⟩),
        ⟨(O.σa ^ k) s₁, hs', u, rfl⟩⟩ := Subtype.ext hc_eq
  change horizBandCircle O hconn s₁ ((O.horizCoreCurveParam hconn s₁).symm _,
    quarterPlusHalf r) = _
  rw [← hc_sub, Homeomorph.symm_apply_apply, horizBandCircle_unitToCircle,
    horizBandRaw_eq_of_strip O hconn s₁ hkL (by linarith [u.2.1]) (by linarith [u.2.2])]
  exact squareMap_congr_fst O hconn rfl (by dsimp only; linarith) _

private noncomputable def vertBandRaw (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (t u : I) : O.Surface hconn :=
  let M := O.vertStreetLength s
  if ht : (t : ℝ) = 1 then O.squareMap hconn s (u, 0)
  else
    let k := Nat.floor ((M : ℝ) * t)
    O.squareMap hconn ((O.σb ^ k) s)
      (u, ⟨(M : ℝ) * t - k,
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) t.2.1)),
        by have hlt : (M : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _; linarith⟩)

private lemma vertBandRaw_eq_of_strip (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {k : ℕ} (hkM : k < O.vertStreetLength s) {t u : I}
    (hlo : (k : ℝ) ≤ (O.vertStreetLength s : ℝ) * t)
    (hhi : (O.vertStreetLength s : ℝ) * t ≤ k + 1) :
    vertBandRaw O hconn s t u =
      O.squareMap hconn ((O.σb ^ k) s)
        (u, ⟨(O.vertStreetLength s : ℝ) * t - k, strip_coord_bounds k hlo hhi⟩) := by
  set M := O.vertStreetLength s
  have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
  rcases eq_or_lt_of_le hhi with heq | hlt
  · have hstep : ((M : ℝ) * t - k : ℝ) = 1 := by linarith
    have h1 : (⟨(M : ℝ) * t - k, strip_coord_bounds k hlo hhi⟩ : I) = 1 := Subtype.ext hstep
    rw [h1, O.squareMap_top hconn ((O.σb ^ k) s) u]
    have hpow : O.σb ((O.σb ^ k) s) = (O.σb ^ (k + 1)) s := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow]
    rcases Nat.lt_or_eq_of_le hkM with hk' | hk'
    · by_cases ht1 : (t : ℝ) = 1
      · exfalso; rw [ht1, mul_one] at heq
        have heqnat : M = k + 1 := by exact_mod_cast heq
        omega
      · dsimp only [vertBandRaw]; simp only [ht1, ↓reduceDIte]
        have hfl : Nat.floor ((M : ℝ) * t) = k + 1 := by
          rw [heq]; exact_mod_cast Nat.floor_natCast (k + 1)
        exact squareMap_congr_snd O hconn (by rw [hfl]) u
          (by dsimp only; rw [hfl, heq]; push_cast; ring)
    · have hk1 : k + 1 = M := by omega
      have ht1 : (t : ℝ) = 1 := by
        have : (M : ℝ) * t = M := by linarith [show (k : ℝ) + 1 = M by exact_mod_cast hk1]
        exact mul_left_cancel₀ hMpos.ne' (by linarith)
      dsimp only [vertBandRaw]
      simp only [ht1, ↓reduceDIte, hk1, show (O.σb ^ M) s = s from O.σb.pow_minimalPeriod s]
  · have ht1 : (t : ℝ) ≠ 1 := by
      intro h; rw [h, mul_one] at hlt
      have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
      linarith
    dsimp only [vertBandRaw]; simp only [ht1, ↓reduceDIte]
    have hfl : Nat.floor ((M : ℝ) * t) = k :=
      Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg M) t.2.1) |>.mpr ⟨hlo, hlt⟩
    exact squareMap_congr_snd O hconn (by rw [hfl]) u (by dsimp only; rw [hfl])

private lemma continuous_vertBandRaw (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Continuous (fun p : I × I ↦ vertBandRaw O hconn s p.1 p.2) := by
  set M := O.vertStreetLength s
  refine continuous_of_strips M (O.vertStreetLength_pos s) _
    (fun k ↦ {p : I × I | (k : ℝ) ≤ M * p.1 ∧ (M : ℝ) * p.1 ≤ k + 1})
    (fun k ↦ (isClosed_le continuous_const (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).inter
      (isClosed_le (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
        continuous_const))
    (fun ⟨t, u⟩ ↦ ?_) (fun k hk ↦ ?_)
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · refine ⟨M - 1, Nat.sub_lt (O.vertStreetLength_pos s) one_pos, ?_⟩
      have hM1 : 1 ≤ M := O.vertStreetLength_pos s
      simp only [mem_ofPred_eq, ht1, mul_one, Nat.cast_sub hM1, Nat.cast_one]
      constructor <;> linarith
    · set k := Nat.floor ((M : ℝ) * t)
      have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
      have hkM : k < M := (Nat.floor_lt (mul_nonneg hMpos.le t.2.1)).mpr (by nlinarith)
      exact ⟨k, hkM, Nat.floor_le (mul_nonneg hMpos.le t.2.1), (Nat.lt_floor_add_one _).le⟩
  · let g : {p : I × I | (k : ℝ) ≤ M * p.1 ∧ (M : ℝ) * p.1 ≤ k + 1} → O.Surface hconn :=
      fun p ↦ O.squareMap hconn ((O.σb ^ k) s)
        (p.1.2, ⟨(M : ℝ) * p.1.1 - k, strip_coord_bounds k p.2.1 p.2.2⟩)
    have hg : Continuous g := (O.squareMap hconn ((O.σb ^ k) s)).continuous.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk (Continuous.subtype_mk (by fun_prop) _))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr fun ⟨⟨t, u⟩, hp⟩ ↦ (vertBandRaw_eq_of_strip O hconn s hk hp.1 hp.2).symm

private noncomputable def vertPath (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) (u : I) :
    Path (O.squareMap hconn s (u, 0)) (O.squareMap hconn s (u, 0)) where
  toFun t := vertBandRaw O hconn s t u
  continuous_toFun :=
    (continuous_vertBandRaw O hconn s).comp (continuous_id.prodMk continuous_const)
  source' := by
    have h := vertBandRaw_eq_of_strip O hconn s (O.vertStreetLength_pos s) (t := 0) (u := u)
      (by simp) (by simp)
    exact h.trans (squareMap_congr_snd O hconn (by simp) u (by simp))
  target' := by dsimp [vertBandRaw]; simp

private noncomputable def vertBandCircle (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    C(Circle × I, O.Surface hconn) where
  toFun p := (vertPath O hconn s p.2).toCircle p.1
  continuous_toFun := by
    let q : I × I → Circle × I := fun p ↦ (TauCeti.unitToCircle p.1, p.2)
    have hq_cont : Continuous q := TauCeti.unitToCircle.continuous.prodMap continuous_id
    have hq_surj : Function.Surjective q := fun ⟨z, u⟩ ↦ by
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective z
      exact ⟨(t, u), Prod.ext ht rfl⟩
    have hq_quot : Topology.IsQuotientMap q :=
      (hq_cont.isClosedMap).isQuotientMap hq_cont hq_surj
    rw [hq_quot.continuous_iff]
    refine (continuous_vertBandRaw O hconn s).congr fun ⟨t, u⟩ ↦ ?_
    change vertBandRaw O hconn s t u = (vertPath O hconn s u).toCircle (TauCeti.unitToCircle t)
    rw [Path.toCircle_unitToCircle]; rfl

private lemma vertBandCircle_unitToCircle (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (t u : I) :
    vertBandCircle O hconn s (TauCeti.unitToCircle t, u) = vertBandRaw O hconn s t u := by
  change (vertPath O hconn s u).toCircle (TauCeti.unitToCircle t) = _
  rw [Path.toCircle_unitToCircle]; rfl

private lemma vertBandCircle_injective_aux (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {z₁ z₂ : Circle} {u₁ u₂ : I} (hu₁ : 0 < (u₁ : ℝ) ∧ (u₁ : ℝ) < 1)
    (hu₂ : 0 < (u₂ : ℝ) ∧ (u₂ : ℝ) < 1)
    (heq : vertBandCircle O hconn s (z₁, u₁) = vertBandCircle O hconn s (z₂, u₂)) :
    z₁ = z₂ ∧ u₁ = u₂ := by
  set M := O.vertStreetLength s
  have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
  obtain ⟨t₁, ht₁, rfl⟩ := exists_unitToCircle_lt_one z₁
  obtain ⟨t₂, ht₂, rfl⟩ := exists_unitToCircle_lt_one z₂
  set k₁ := Nat.floor ((M : ℝ) * t₁)
  set k₂ := Nat.floor ((M : ℝ) * t₂)
  have hk₁M : k₁ < M := (Nat.floor_lt (mul_nonneg hMpos.le t₁.2.1)).mpr (by nlinarith)
  have hk₂M : k₂ < M := (Nat.floor_lt (mul_nonneg hMpos.le t₂.2.1)).mpr (by nlinarith)
  have hlo₁ : (k₁ : ℝ) ≤ (M : ℝ) * t₁ := Nat.floor_le (mul_nonneg hMpos.le t₁.2.1)
  have hhi₁ : (M : ℝ) * t₁ < k₁ + 1 := Nat.lt_floor_add_one _
  have hlo₂ : (k₂ : ℝ) ≤ (M : ℝ) * t₂ := Nat.floor_le (mul_nonneg hMpos.le t₂.2.1)
  have hhi₂ : (M : ℝ) * t₂ < k₂ + 1 := Nat.lt_floor_add_one _
  rw [vertBandCircle_unitToCircle, vertBandCircle_unitToCircle,
    vertBandRaw_eq_of_strip O hconn s hk₁M hlo₁ hhi₁.le,
    vertBandRaw_eq_of_strip O hconn s hk₂M hlo₂ hhi₂.le] at heq
  have hres := O.squareMap_eq_of_mem_vertBand hconn hu₁
    (hv₁ := ⟨by dsimp; linarith, by dsimp; linarith⟩) hu₂
    (hv₂ := ⟨by dsimp; linarith, by dsimp; linarith⟩) heq
  have hk12 : k₁ = k₂ :=
    nat_pow_eq_of_lt_minimalPeriod O.σb s hk₁M hk₂M hres.1
  have hv12 : (M : ℝ) * t₁ - k₁ = (M : ℝ) * t₂ - k₂ := congrArg Subtype.val hres.2.2
  have ht_eq : t₁ = t₂ := Subtype.ext <| mul_left_cancel₀ hMpos.ne' <| by
    have hk' : (k₁ : ℝ) = k₂ := by exact_mod_cast hk12
    linarith
  exact ⟨congrArg TauCeti.unitToCircle ht_eq, hres.2.1⟩

private lemma vertBandCircle_mem_coreCurve (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (z : Circle) : vertBandCircle O hconn s (z, halfUnit) ∈ O.vertCoreCurve hconn s := by
  set M := O.vertStreetLength s
  have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
  obtain ⟨t, ht, rfl⟩ := exists_unitToCircle_lt_one z
  set k := Nat.floor ((M : ℝ) * t)
  have hkM : k < M := (Nat.floor_lt (mul_nonneg hMpos.le t.2.1)).mpr (by nlinarith)
  rw [vertBandCircle_unitToCircle, vertBandRaw_eq_of_strip O hconn s hkM
    (Nat.floor_le (mul_nonneg hMpos.le t.2.1)) (Nat.lt_floor_add_one _).le]
  exact ⟨(O.σb ^ k) s, ⟨(k : ℤ), by simp⟩, _, rfl⟩

/-- Canonical circle homeomorphism `Circle ≃ₜ O.vertCoreCurve hconn s` parametrizing the vertical
core curve of `s`. -/
noncomputable def vertCoreCurveParam (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Circle ≃ₜ O.vertCoreCurve hconn s := by
  let f : C(Circle, O.vertCoreCurve hconn s) :=
    ⟨fun z ↦ ⟨vertBandCircle O hconn s (z, halfUnit), vertBandCircle_mem_coreCurve O hconn s z⟩,
      Continuous.subtype_mk ((vertBandCircle O hconn s).continuous.comp
        (continuous_id.prodMk continuous_const)) _⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro z₁ z₂ h
      exact (vertBandCircle_injective_aux O hconn s
        halfUnit_mem_open halfUnit_mem_open (congrArg Subtype.val h)).1
    · rintro ⟨p, s', hs', v, rfl⟩
      set M := O.vertStreetLength s
      have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
      obtain ⟨k, hkM, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σb hs'
      let t : I := ⟨((k : ℝ) + v) / M,
        div_nonneg (add_nonneg (Nat.cast_nonneg k) v.2.1) hMpos.le,
        (div_le_one hMpos).mpr (by
          have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
          linarith [v.2.2])⟩
      refine ⟨TauCeti.unitToCircle t, Subtype.ext ?_⟩
      change vertBandCircle O hconn s (TauCeti.unitToCircle t, halfUnit) = _
      rw [vertBandCircle_unitToCircle]
      have hmul : (M : ℝ) * t = k + v := by dsimp [t]; field_simp [hMpos.ne']
      rw [vertBandRaw_eq_of_strip O hconn s hkM (by linarith [v.2.1]) (by linarith [v.2.2])]
      exact squareMap_congr_snd O hconn rfl halfUnit (by dsimp only; linarith)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) f.continuous

/-- Endpoint evaluation of `O.vertCoreCurveParam hconn s` at `1 : Circle`. -/
@[simp, grind =]
lemma vertCoreCurveParam_one (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    (O.vertCoreCurveParam hconn s 1 : O.Surface hconn) =
      O.squareMap hconn s (⟨1 / 2, by norm_num, by norm_num⟩, 0) := by
  rw [← TauCeti.unitToCircle_one]
  change vertBandCircle O hconn s (TauCeti.unitToCircle 1, halfUnit) =
    O.squareMap hconn s (halfUnit, 0)
  rw [vertBandCircle_unitToCircle]
  dsimp only [vertBandRaw]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Strip evaluation of `O.vertCoreCurveParam hconn s` at `TauCeti.unitToCircle t` on the `k`-th
square along `O.vertStreet s`. -/
lemma vertCoreCurveParam_unitToCircle_of_strip (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    {k : ℕ} (hk : k < O.vertStreetLength s) {t : I}
    (hlo : (k : ℝ) ≤ (O.vertStreetLength s : ℝ) * t)
    (hhi : (O.vertStreetLength s : ℝ) * t ≤ k + 1) :
    (O.vertCoreCurveParam hconn s (TauCeti.unitToCircle t) : O.Surface hconn) =
      O.squareMap hconn ((O.σb ^ k) s)
        (⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨(O.vertStreetLength s : ℝ) * t - k, sub_nonneg.mpr hlo, by linarith⟩) := by
  change vertBandCircle O hconn s (TauCeti.unitToCircle t, halfUnit) = _
  rw [vertBandCircle_unitToCircle, vertBandRaw_eq_of_strip O hconn s hk hlo hhi]
  rfl

/-- `O.vertCoreCurve hconn s` is a simple closed curve in `O.Surface hconn`. -/
lemma vertCoreCurve_isSimpleClosedCurve (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    TopologicalSpace.IsSimpleClosedCurve (O.vertCoreCurve hconn s) :=
  ⟨O.vertCoreCurveParam hconn s⟩

private lemma vertBicollar_band_eq (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    (fun p : O.vertCoreCurve hconn s × I ↦
        vertBandCircle O hconn s ((O.vertCoreCurveParam hconn s).symm p.1, quarterPlusHalf p.2)) ''
      (Set.univ ×ˢ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 1}) =
      {p : O.Surface hconn | ∃ s' ∈ O.vertStreet s, ∃ u v : I,
        (1 / 4 < (u : ℝ) ∧ (u : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p} := by
  ext p; constructor
  · rintro ⟨⟨c, r⟩, ⟨_, hr⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (O.vertCoreCurveParam hconn s).surjective c
    dsimp only
    rw [Homeomorph.symm_apply_apply]
    set M := O.vertStreetLength s
    have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
    obtain ⟨t, ht, rfl⟩ := exists_unitToCircle_lt_one z
    set k := Nat.floor ((M : ℝ) * t)
    have hkM : k < M := (Nat.floor_lt (mul_nonneg hMpos.le t.2.1)).mpr (by nlinarith)
    rw [vertBandCircle_unitToCircle, vertBandRaw_eq_of_strip O hconn s hkM
      (Nat.floor_le (mul_nonneg hMpos.le t.2.1)) (Nat.lt_floor_add_one _).le]
    exact ⟨(O.σb ^ k) s, ⟨(k : ℤ), by simp⟩, quarterPlusHalf r, _,
      quarterPlusHalf_mem_inner r hr, rfl⟩
  · rintro ⟨s', hs', u, v, hu, rfl⟩
    set M := O.vertStreetLength s
    have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
    obtain ⟨k, hkM, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σb hs'
    let t : I := ⟨((k : ℝ) + v) / M,
      div_nonneg (add_nonneg (Nat.cast_nonneg k) v.2.1) hMpos.le,
      (div_le_one hMpos).mpr (by
        have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
        linarith [v.2.2])⟩
    let r : I := ⟨2 * (u : ℝ) - 1 / 2, by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨(O.vertCoreCurveParam hconn s (TauCeti.unitToCircle t), r),
      ⟨mem_univ _, ⟨by dsimp [r]; linarith [hu.1], by dsimp [r]; linarith [hu.2]⟩⟩, ?_⟩
    dsimp only
    rw [Homeomorph.symm_apply_apply, vertBandCircle_unitToCircle]
    have hmul : (M : ℝ) * t = k + v := by dsimp [t]; field_simp [hMpos.ne']
    rw [vertBandRaw_eq_of_strip O hconn s hkM (by linarith [v.2.1]) (by linarith [v.2.2])]
    have hrq : quarterPlusHalf r = u := by ext; dsimp [quarterPlusHalf, r]; ring
    rw [hrq]
    exact squareMap_congr_snd O hconn rfl u (by dsimp only; linarith)

/-- Canonical transverse bicollar `TopologicalSpace.TransverseBicollar (O.vertCoreCurve hconn s)`
covering the horizontal neighborhood `u ∈ [1 / 4, 3 / 4]` around `O.vertCoreCurve hconn s`. -/
noncomputable def vertBicollar (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    TopologicalSpace.TransverseBicollar (O.vertCoreCurve hconn s) :=
  TopologicalSpace.TransverseBicollar.ofInjective
    (vertCoreCurve_isSimpleClosedCurve O hconn s).isCompact
    ((vertBandCircle O hconn s).comp
      (ContinuousMap.prodMap
        ((O.vertCoreCurveParam hconn s).symm : C(O.vertCoreCurve hconn s, Circle))
        ⟨quarterPlusHalf, Continuous.subtype_mk (by fun_prop) _⟩))
    (fun ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ h ↦ by
      have h' := vertBandCircle_injective_aux O hconn s
        (quarterPlusHalf_mem_open r₁) (quarterPlusHalf_mem_open r₂) h
      exact Prod.ext ((O.vertCoreCurveParam hconn s).symm.injective h'.1)
        (quarterPlusHalf_injective h'.2))
    (by
      change IsOpen ((fun p : O.vertCoreCurve hconn s × I ↦
          vertBandCircle O hconn s
            ((O.vertCoreCurveParam hconn s).symm p.1, quarterPlusHalf p.2)) ''
        (Set.univ ×ˢ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 1}))
      rw [vertBicollar_band_eq, O.isOpen_surface_iff_preimage_squareMap]
      intro s''
      by_cases hs'' : s'' ∈ O.vertStreet s
      · have hpre : O.squareMap hconn s'' ⁻¹'
            {p : O.Surface hconn | ∃ s' ∈ O.vertStreet s, ∃ u v : I,
              (1 / 4 < (u : ℝ) ∧ (u : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p} =
            {u : I | 1 / 4 < (u : ℝ) ∧ (u : ℝ) < 3 / 4} ×ˢ Set.univ := by
          ext ⟨u'', v''⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
          constructor
          · rintro ⟨s', _, u', v', hu', heq⟩
            have huc : Circle.exp (2 * Real.pi * (u'' : ℝ)) = Circle.exp (2 * Real.pi * u') := by
              simpa [O.horizCircleProj_squareMap] using congrArg (O.horizCircleProj hconn) heq.symm
            rw [circle_exp_two_pi_eq_of_mem_quarter u''.2 hu' huc]; exact hu'
          · intro hu''; exact ⟨s'', hs'', u'', v'', hu'', rfl⟩
        rw [hpre]
        exact ((isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)).prod isOpen_univ
      · have hpre : O.squareMap hconn s'' ⁻¹'
            {p : O.Surface hconn | ∃ s' ∈ O.vertStreet s, ∃ u v : I,
              (1 / 4 < (u : ℝ) ∧ (u : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p} = ∅ := by
          ext ⟨u'', v''⟩; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨s', hs', u', v', hu', heq⟩
          have hu_eq : (u'' : ℝ) = u' := circle_exp_two_pi_eq_of_mem_quarter u''.2 hu' <| by
            simpa [O.horizCircleProj_squareMap] using congrArg (O.horizCircleProj hconn) heq.symm
          have hu'' : 0 < (u'' : ℝ) ∧ (u'' : ℝ) < 1 :=
            ⟨by linarith [hu_eq, hu'.1], by linarith [hu_eq, hu'.2]⟩
          have hu'_open : 0 < (u' : ℝ) ∧ (u' : ℝ) < 1 :=
            ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
          have shift : ∀ (s₀ : Sq) (u₀ v₀ : I),
              ∃ s₀' : Sq, ∃ v₀' : I, (0 ≤ (v₀' : ℝ) ∧ (v₀' : ℝ) < 1) ∧
                (s₀' ∈ O.vertStreet s ↔ s₀ ∈ O.vertStreet s) ∧
                O.squareMap hconn s₀ (u₀, v₀) = O.squareMap hconn s₀' (u₀, v₀') := fun s₀ u₀ v₀ ↦ by
            rcases eq_or_lt_of_le v₀.2.2 with hv1 | hv1
            · refine ⟨O.σb s₀, 0, ⟨le_rfl, zero_lt_one⟩, ?_, ?_⟩
              · simp only [mem_vertStreet_iff]
                exact ⟨fun h ↦ h.trans ⟨-1, by simp⟩, fun h ↦ h.trans ⟨1, by simp⟩⟩
              · have hv1' : v₀ = 1 := Subtype.ext hv1
                rw [hv1', O.squareMap_top]
            · exact ⟨s₀, v₀, ⟨v₀.2.1, hv1⟩, Iff.rfl, rfl⟩
          obtain ⟨s₁', v₁', hv₁', hs₁', heq₁⟩ := shift s'' u'' v''
          obtain ⟨s₂', v₂', hv₂', hs₂', heq₂⟩ := shift s' u' v'
          have hmem := (O.squareMap_eq_of_mem_vertBand hconn hu'' hv₁' hu'_open hv₂'
            (heq₁.symm.trans (heq.symm.trans heq₂))).1
          exact hs'' (hs₁'.mp (hmem ▸ hs₂'.mpr hs'))
        rw [hpre]; exact isOpen_empty)
    (fun c ↦ by
      obtain ⟨z, rfl⟩ := (O.vertCoreCurveParam hconn s).surjective c
      change vertBandCircle O hconn s ((O.vertCoreCurveParam hconn s).symm
        (O.vertCoreCurveParam hconn s z), quarterPlusHalf halfUnit) = _
      rw [Homeomorph.symm_apply_apply, quarterPlusHalf_half]
      rfl)

/-- Characterization of the open interior band `(O.vertBicollar hconn s).interior`. -/
lemma mem_vertBicollar_interior_iff (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (p : O.Surface hconn) :
    p ∈ (O.vertBicollar hconn s).interior ↔
      ∃ s' ∈ O.vertStreet s, ∃ u v : I,
        (1 / 4 < (u : ℝ) ∧ (u : ℝ) < 3 / 4) ∧ O.squareMap hconn s' (u, v) = p := by
  change p ∈ (fun q : O.vertCoreCurve hconn s × I ↦
      vertBandCircle O hconn s
        ((O.vertCoreCurveParam hconn s).symm q.1, quarterPlusHalf q.2)) ''
    (Set.univ ×ˢ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 1}) ↔ _
  rw [vertBicollar_band_eq]
  exact Iff.rfl

/-- Evaluating `O.vertBicollar hconn s₁` on a square `(s', r, v)` along `O.vertStreet s₁`
recovers `O.squareMap hconn s' (1 / 4 + r / 2, v)`. -/
theorem vertBicollar_apply_squareMap (O : Origami Sq) (hconn : O.IsConnected) (s₁ s' : Sq)
    (hs' : s' ∈ O.vertStreet s₁) (v r : I) :
    (O.vertBicollar hconn s₁)
        (⟨O.squareMap hconn s' (⟨1 / 2, by norm_num, by norm_num⟩, v), ⟨s', hs', v, rfl⟩⟩, r) =
      O.squareMap hconn s'
        (⟨1 / 4 + (r : ℝ) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, v) := by
  set M := O.vertStreetLength s₁
  have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s₁
  obtain ⟨k, hkM, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σb hs'
  let t : I := ⟨((k : ℝ) + v) / M,
    div_nonneg (add_nonneg (Nat.cast_nonneg k) v.2.1) hMpos.le,
    (div_le_one hMpos).mpr (by
      have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
      linarith [v.2.2])⟩
  have hmul : (M : ℝ) * t = k + v := by dsimp [t]; field_simp [hMpos.ne']
  have hc_eq : (O.vertCoreCurveParam hconn s₁ (TauCeti.unitToCircle t) : O.Surface hconn) =
      O.squareMap hconn ((O.σb ^ k) s₁) (⟨1 / 2, by norm_num, by norm_num⟩, v) := by
    rw [O.vertCoreCurveParam_unitToCircle_of_strip hconn s₁ hkM
      (by linarith [v.2.1]) (by linarith [v.2.2])]
    exact squareMap_congr_snd O hconn rfl _ (by dsimp only; linarith)
  have hc_sub : O.vertCoreCurveParam hconn s₁ (TauCeti.unitToCircle t) =
      ⟨O.squareMap hconn ((O.σb ^ k) s₁) (⟨1 / 2, by norm_num, by norm_num⟩, v),
        ⟨(O.σb ^ k) s₁, hs', v, rfl⟩⟩ := Subtype.ext hc_eq
  change vertBandCircle O hconn s₁ ((O.vertCoreCurveParam hconn s₁).symm _,
    quarterPlusHalf r) = _
  rw [← hc_sub, Homeomorph.symm_apply_apply, vertBandCircle_unitToCircle,
    vertBandRaw_eq_of_strip O hconn s₁ hkM (by linarith [v.2.1]) (by linarith [v.2.2])]
  exact squareMap_congr_snd O hconn rfl _ (by dsimp only; linarith)

end CoreCurvesAndBicollars

end Origami
end Dynamics

