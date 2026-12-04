module

public import PaperLib.Dynamics.Surface.GeometricOrigami.CoreCurves

/-!
# Essentiality, Exact Geometric Intersection Numbers, and Single-Cylinder Origami Witnesses

Proves essentiality of horizontal and vertical origami core curves via nonzero projected circle
degrees under `O.horizCircleProj hconn` and `O.vertCircleProj hconn`, computes the exact
intersection set `horizCoreCurve_inter_vertCoreCurve` and bicollar mapping degree
`circleDegree_horizBicollar_vertCoreCurve`, and proves the exact geometric intersection formula

$$i([\alpha_{s_1}], [\beta_{s_2}]) =
  |\mathcal{O}_{\sigma_a}(s_1) \cap \mathcal{O}_{\sigma_b}(s_2)|,$$

yielding $i(\alpha, \beta) = |\mathrm{Sq}|$ on every $(1, 1)$ single-cylinder origami, instantiated
on concrete genus-$1$ (`Origami.trivial`), genus-$2$ (`fourSquareGenusTwo`), and genus-$3$
(`fiveSquareGenusThree`) witnesses.

## Main declarations

- `Dynamics.Origami.circleDegree_horizCircleProj_horizCoreCurve`,
  `Dynamics.Origami.circleDegree_vertCircleProj_vertCoreCurve`,
  `Dynamics.Origami.isEssentialSimpleClosedCurve_horizCoreCurve`,
  `Dynamics.Origami.isEssentialSimpleClosedCurve_vertCoreCurve`:
  projected circle degrees equal street lengths and certify essentiality.
- `Dynamics.Origami.horizCoreCurve_inter_vertCoreCurve`,
  `Dynamics.Origami.encard_horizCoreCurve_inter_vertCoreCurve`,
  `Dynamics.Origami.circleDegree_horizBicollar_vertCoreCurve`,
  `Dynamics.Origami.geomIntersectionNum_horizCoreCurve_vertCoreCurve`,
  `Dynamics.Origami.geomIntersectionNum_horizCoreCurve_vertCoreCurve_of_isCycleOn`:
  exact intersection set, bicollar degree, and exact geometric intersection number.
- `Dynamics.Origami.fourSquareGenusTwo`, `Dynamics.Origami.isConnected_fourSquareGenusTwo`,
  `Dynamics.Origami.genus_fourSquareGenusTwo`, `Dynamics.Origami.fiveSquareGenusThree`,
  `Dynamics.Origami.isConnected_fiveSquareGenusThree`,
  `Dynamics.Origami.genus_fiveSquareGenusThree`,
  `Dynamics.Origami.geomIntersectionNum_horizCoreCurve_vertCoreCurve_trivial`,
  `Dynamics.Origami.geomIntersectionNum_horizCoreCurve_vertCoreCurve_fourSquareGenusTwo`,
  `Dynamics.Origami.geomIntersectionNum_horizCoreCurve_vertCoreCurve_fiveSquareGenusThree`:
  explicit $(1, 1)$ genus-$1$, genus-$2$, and genus-$3$ geometric intersection witnesses.
-/

public section

open Complex Real Set Topology
open scoped unitInterval

namespace Dynamics
namespace Origami

/-! ### 1. Local Strip-Continuity, Circle-Interval, and Cycle Helpers -/

section Helpers

private noncomputable def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma halfUnit_mem_open : 0 < (halfUnit : ℝ) ∧ (halfUnit : ℝ) < 1 := by
  norm_num [halfUnit]

private lemma halfUnit_mem_quarter : 1 / 4 < (halfUnit : ℝ) ∧ (halfUnit : ℝ) < 3 / 4 := by
  norm_num [halfUnit]

private lemma strip_coord_bounds {L : ℕ} (k : ℕ) {t : I}
    (hk1 : (k : ℝ) ≤ (L : ℝ) * t) (hk2 : (L : ℝ) * t ≤ k + 1) :
    0 ≤ (L : ℝ) * t - k ∧ (L : ℝ) * t - k ≤ 1 :=
  ⟨by linarith, by linarith⟩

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

private lemma circle_exp_two_pi_mul_nat (n : ℕ) : Circle.exp (2 * Real.pi * (n : ℝ)) = 1 := by
  simpa using Circle.exp_two_pi_mul_int (n : ℤ)

private lemma continuous_of_strips_I {Y : Type*} [TopologicalSpace Y]
    (L : ℕ) (_hL : 0 < L) (f : I → Y)
    (strip : ℕ → Set I) (hclosed : ∀ k, IsClosed (strip k))
    (hcover : ∀ t : I, ∃ k < L, t ∈ strip k)
    (hcont : ∀ k < L, ContinuousOn f (strip k)) : Continuous f := by
  have hind : ∀ n ≤ L, ContinuousOn f (⋃ k ∈ Finset.range n, strip k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : n ≤ L := Nat.le_of_succ_le hn
      have hrew : (⋃ k ∈ Finset.range (n + 1), strip k) =
          (⋃ k ∈ Finset.range n, strip k) ∪ strip n := by
        ext t; simp only [mem_iUnion, Finset.mem_range, mem_union, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨k, hk | rfl, ht⟩
          · exact Or.inl ⟨k, hk, ht⟩
          · exact Or.inr ht
        · rintro (⟨k, hk, ht⟩ | ht)
          · exact ⟨k, Or.inl hk, ht⟩
          · exact ⟨n, Or.inr rfl, ht⟩
      rw [hrew]
      refine (ih hsub).union_of_isClosed (hcont n hn) ?_ (hclosed n)
      exact isClosed_biUnion_finset fun k _ ↦ hclosed k
  have huniv : (⋃ k ∈ Finset.range L, strip k) = Set.univ := by
    ext t; simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
    obtain ⟨k, hk, ht⟩ := hcover t
    exact ⟨k, hk, ht⟩
  exact continuousOn_univ.mp (huniv ▸ hind L le_rfl)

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

private noncomputable def bicollarStepWeight {Sq : Type*} (O : Origami Sq) (s₁ s₂ : Sq)
    (j : ℕ) : ℕ :=
  by classical exact if (O.σb ^ j) s₂ ∈ O.horizStreet s₁ then 1 else 0

private noncomputable def bicollarPrefixCount {Sq : Type*} (O : Origami Sq) (s₁ s₂ : Sq)
    (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range j, bicollarStepWeight O s₁ s₂ r

private noncomputable def bicollarStepAngle {Sq : Type*} (O : Origami Sq) (s₁ : Sq) (s' : Sq)
    (v : ℝ) : ℝ :=
  by classical
  exact if s' ∈ O.horizStreet s₁ then
    if v ≤ 1 / 4 then 0
    else if v ≤ 3 / 4 then 2 * Real.pi * (2 * v - 1 / 2)
    else 2 * Real.pi
  else 0

private lemma bicollarStepAngle_zero {Sq : Type*} (O : Origami Sq) (s₁ s' : Sq) :
    bicollarStepAngle O s₁ s' 0 = 0 := by
  classical
  dsimp only [bicollarStepAngle]
  split_ifs <;> first | rfl | linarith

private lemma bicollarStepAngle_one {Sq : Type*} (O : Origami Sq) (s₁ s₂ : Sq) (k : ℕ) :
    bicollarStepAngle O s₁ ((O.σb ^ k) s₂) 1 =
      2 * Real.pi * (bicollarStepWeight O s₁ s₂ k : ℝ) := by
  classical
  dsimp only [bicollarStepAngle, bicollarStepWeight]
  split_ifs with hs hv14 hv34
  · linarith
  · linarith
  · simp
  · simp

private lemma continuous_bicollarStepAngle {Sq : Type*} (O : Origami Sq) (s₁ s' : Sq) :
    Continuous (bicollarStepAngle O s₁ s') := by
  classical
  by_cases hs : s' ∈ O.horizStreet s₁
  · have heq : bicollarStepAngle O s₁ s' = fun v ↦
        if v ≤ 1 / 4 then 0
        else if v ≤ 3 / 4 then 2 * Real.pi * (2 * v - 1 / 2) else 2 * Real.pi := by
      ext v; simp [bicollarStepAngle, hs]
    rw [heq]
    let f : ℝ → ℝ := fun v ↦
      if v ≤ 1 / 4 then 0 else if v ≤ 3 / 4 then 2 * Real.pi * (2 * v - 1 / 2) else 2 * Real.pi
    have hc1 : ContinuousOn f (Iic (1 / 4)) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun v hv ↦ by
        dsimp only [f]; split_ifs <;> [rfl; linarith [mem_Iic.mp hv]; linarith [mem_Iic.mp hv]]
    have hc2 : ContinuousOn f (Icc (1 / 4) (3 / 4)) :=
      (Continuous.continuousOn
          (by fun_prop : Continuous fun v : ℝ ↦ 2 * Real.pi * (2 * v - 1 / 2))).congr
        fun v hv ↦ by
          dsimp only [f]
          split_ifs with h14 h34
          · rw [show v = 1 / 4 by linarith [hv.1]]; ring
          · rfl
          · exfalso; exact h34 hv.2
    have hc3 : ContinuousOn f (Ici (3 / 4)) :=
      (continuousOn_const (c := 2 * Real.pi)).congr fun v hv ↦ by
        dsimp only [f]
        split_ifs with h14 h34
        · linarith [mem_Ici.mp hv]
        · rw [show v = 3 / 4 by linarith [mem_Ici.mp hv]]; ring
        · rfl
    have hc12 : ContinuousOn f (Iic (3 / 4)) := by
      have hcov : Iic (1 / 4 : ℝ) ∪ Icc (1 / 4) (3 / 4) = Iic (3 / 4) := by
        ext v; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro h
        · rcases h with h | h <;> linarith
        · rcases le_total v (1 / 4) with h14 | h14
          · exact Or.inl h14
          · exact Or.inr ⟨h14, h⟩
      exact hcov ▸ hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
    have hcov : Iic (3 / 4 : ℝ) ∪ Ici (3 / 4) = Set.univ := by
      ext v; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total _ _
    exact continuousOn_univ.mp (hcov ▸ hc12.union_of_isClosed hc3 isClosed_Iic isClosed_Ici)
  · have heq : bicollarStepAngle O s₁ s' = fun _ ↦ 0 := by ext v; simp [bicollarStepAngle, hs]
    rw [heq]; exact continuous_const

private noncomputable def bicollarLift {Sq : Type*} (O : Origami Sq) (s₁ s₂ : Sq) (t : I) : ℝ :=
  let M := O.vertStreetLength s₂
  if _ht : (t : ℝ) = 1 then 2 * Real.pi * (bicollarPrefixCount O s₁ s₂ M : ℝ)
  else
    let k := Nat.floor ((M : ℝ) * t)
    2 * Real.pi * (bicollarPrefixCount O s₁ s₂ k : ℝ) +
      bicollarStepAngle O s₁ ((O.σb ^ k) s₂) ((M : ℝ) * t - k)

private lemma bicollarLift_eq_of_strip {Sq : Type*} [Finite Sq] (O : Origami Sq) (s₁ s₂ : Sq)
    {k : ℕ} (hkM : k < O.vertStreetLength s₂) {t : I}
    (hlo : (k : ℝ) ≤ (O.vertStreetLength s₂ : ℝ) * t)
    (hhi : (O.vertStreetLength s₂ : ℝ) * t ≤ k + 1) :
    bicollarLift O s₁ s₂ t =
      2 * Real.pi * (bicollarPrefixCount O s₁ s₂ k : ℝ) +
        bicollarStepAngle O s₁ ((O.σb ^ k) s₂) ((O.vertStreetLength s₂ : ℝ) * t - k) := by
  set M := O.vertStreetLength s₂
  have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s₂
  rcases eq_or_lt_of_le hhi with heq | hlt
  · have hstep : (M : ℝ) * t - k = 1 := by linarith
    have hsucc : (bicollarPrefixCount O s₁ s₂ (k + 1) : ℝ) =
        (bicollarPrefixCount O s₁ s₂ k : ℝ) + (bicollarStepWeight O s₁ s₂ k : ℝ) := by
      dsimp only [bicollarPrefixCount]; rw [Finset.sum_range_succ, Nat.cast_add]
    rw [hstep, bicollarStepAngle_one]
    rcases Nat.lt_or_eq_of_le hkM with hk' | hk'
    · have ht1 : (t : ℝ) ≠ 1 := by
        intro h; rw [h, mul_one] at heq
        have heqnat : M = k + 1 := by exact_mod_cast heq
        omega
      dsimp only [bicollarLift]
      split_ifs with ht
      · exact absurd ht ht1
      · have hfl : Nat.floor ((M : ℝ) * t) = k + 1 := by
          rw [heq]; exact_mod_cast Nat.floor_natCast (k + 1)
        rw [hfl, heq, Nat.cast_add, Nat.cast_one, sub_self, bicollarStepAngle_zero, add_zero, hsucc]
        ring
    · have hk1 : M = k + 1 := by omega
      have ht1 : (t : ℝ) = 1 := by
        have : (M : ℝ) * t = M := by linarith [show (k : ℝ) + 1 = M by exact_mod_cast hk1.symm]
        exact mul_left_cancel₀ hMpos.ne' (by linarith)
      dsimp only [bicollarLift]
      split_ifs
      change 2 * Real.pi * (bicollarPrefixCount O s₁ s₂ M : ℝ) = _
      rw [hk1, hsucc]; ring
  · have ht1 : (t : ℝ) ≠ 1 := by
      intro h; rw [h, mul_one] at hlt
      have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hkM
      linarith
    dsimp only [bicollarLift]
    split_ifs with ht
    · exact absurd ht ht1
    · have hfl : Nat.floor ((M : ℝ) * t) = k :=
        Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg M) t.2.1) |>.mpr ⟨hlo, hlt⟩
      rw [hfl]

private lemma continuous_bicollarLift {Sq : Type*} [Finite Sq] (O : Origami Sq) (s₁ s₂ : Sq) :
    Continuous (bicollarLift O s₁ s₂) := by
  set M := O.vertStreetLength s₂
  refine continuous_of_strips_I M (O.vertStreetLength_pos s₂) _
    (fun k ↦ {t : I | (k : ℝ) ≤ M * t ∧ (M : ℝ) * t ≤ k + 1})
    (fun k ↦ (isClosed_le continuous_const (continuous_const.mul continuous_subtype_val)).inter
      (isClosed_le (continuous_const.mul continuous_subtype_val) continuous_const))
    (fun t ↦ ?_) (fun k hk ↦ ?_)
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · refine ⟨M - 1, Nat.sub_lt (O.vertStreetLength_pos s₂) one_pos, ?_⟩
      dsimp only [mem_ofPred_eq]
      have hM1 : 1 ≤ M := O.vertStreetLength_pos s₂
      rw [ht1, mul_one, Nat.cast_sub hM1, Nat.cast_one]; constructor <;> linarith
    · set k := Nat.floor ((M : ℝ) * t)
      have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s₂
      have hkM : k < M := (Nat.floor_lt (mul_nonneg hMpos.le t.2.1)).mpr (by nlinarith)
      exact ⟨k, hkM, Nat.floor_le (mul_nonneg hMpos.le t.2.1), (Nat.lt_floor_add_one _).le⟩
  · have hg : Continuous fun t : I ↦ 2 * Real.pi * (bicollarPrefixCount O s₁ s₂ k : ℝ) +
        bicollarStepAngle O s₁ ((O.σb ^ k) s₂) ((O.vertStreetLength s₂ : ℝ) * t - k) :=
      continuous_const.add ((continuous_bicollarStepAngle O s₁ ((O.σb ^ k) s₂)).comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    exact hg.continuousOn.congr fun t ht ↦ bicollarLift_eq_of_strip O s₁ s₂ hk ht.1 ht.2

private lemma bicollarPrefixCount_eq_ncard {Sq : Type*} [Finite Sq] (O : Origami Sq)
    (s₁ s₂ : Sq) :
    (bicollarPrefixCount O s₁ s₂ (O.vertStreetLength s₂) : ℤ) =
      ((O.horizStreet s₁ ∩ O.vertStreet s₂).ncard : ℤ) := by
  classical
  cases nonempty_fintype Sq
  set M := O.vertStreetLength s₂
  have hsum : bicollarPrefixCount O s₁ s₂ M =
      (Finset.univ.filter (fun k : Fin M ↦ (O.σb ^ (k : ℕ)) s₂ ∈ O.horizStreet s₁)).card := by
    dsimp only [bicollarPrefixCount, bicollarStepWeight]
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  have hset : (Finset.univ.filter (fun s' : Sq ↦ s' ∈ O.horizStreet s₁ ∩ O.vertStreet s₂)).card =
      (O.horizStreet s₁ ∩ O.vertStreet s₂).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext s'; simp
  rw [hsum, ← hset]; congr 1
  refine Finset.card_bij (fun k _ ↦ (O.σb ^ (k : ℕ)) s₂) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2, ⟨(k : ℤ), by simp⟩⟩
  · intro k₁ _ k₂ _ heq
    exact Fin.ext (nat_pow_eq_of_lt_minimalPeriod O.σb s₂ k₁.2 k₂.2 heq)
  · intro s' hs'
    rw [Finset.mem_filter] at hs'
    obtain ⟨k, hkM, rfl⟩ := exists_nat_lt_minimalPeriod_of_sameCycle O.σb hs'.2.2
    exact ⟨⟨k, hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.2.1⟩, rfl⟩

end Helpers

/-! ### 2. Circle Degrees, Essentiality, and Exact Geometric Intersection Numbers -/

section EssentialityAndIntersection

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

private noncomputable def horizLoop (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Path (O.squareMap hconn s (0, halfUnit)) (O.squareMap hconn s (0, halfUnit)) where
  toFun t := (O.horizCoreCurveParam hconn s (TauCeti.unitToCircle t) : O.Surface hconn)
  continuous_toFun := continuous_subtype_val.comp
    ((O.horizCoreCurveParam hconn s).continuous.comp TauCeti.unitToCircle.continuous)
  source' := by rw [TauCeti.unitToCircle_zero, O.horizCoreCurveParam_one]; rfl
  target' := by rw [TauCeti.unitToCircle_one, O.horizCoreCurveParam_one]; rfl

private noncomputable def vertLoop (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    Path (O.squareMap hconn s (halfUnit, 0)) (O.squareMap hconn s (halfUnit, 0)) where
  toFun t := (O.vertCoreCurveParam hconn s (TauCeti.unitToCircle t) : O.Surface hconn)
  continuous_toFun := continuous_subtype_val.comp
    ((O.vertCoreCurveParam hconn s).continuous.comp TauCeti.unitToCircle.continuous)
  source' := by rw [TauCeti.unitToCircle_zero, O.vertCoreCurveParam_one]; rfl
  target' := by rw [TauCeti.unitToCircle_one, O.vertCoreCurveParam_one]; rfl

/-- The horizontal core curve `O.horizCoreCurve hconn s` projects along `O.horizCircleProj hconn`
with mapping degree equal to the horizontal street length `O.horizStreetLength s`. -/
theorem circleDegree_horizCircleProj_horizCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) :
    (TopologicalSpace.circleRestrict (O.horizCircleProj hconn)
      (O.horizCoreCurveParam hconn s)).circleDegree = (O.horizStreetLength s : ℤ) := by
  set L := O.horizStreetLength s
  let γ := (horizLoop O hconn s).map (O.horizCircleProj hconn).continuous
  have heq : TopologicalSpace.circleRestrict (O.horizCircleProj hconn)
      (O.horizCoreCurveParam hconn s) = γ.toCircle := by
    ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [TopologicalSpace.circleRestrict_apply, γ.toCircle_unitToCircle]; rfl
  rw [heq, ContinuousMap.circleDegree_toCircle]
  refine Circle.degree_eq_of_sub_eq γ (θ := fun t : I ↦ 2 * Real.pi * ((L : ℝ) * t))
    (by fun_prop) (fun t ↦ ?_) (by simp; ring)
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · have ht1' : t = 1 := Subtype.ext ht1
    rw [ht1']
    change Circle.exp (2 * Real.pi * ((L : ℝ) * 1)) =
      O.horizCircleProj hconn (O.horizCoreCurveParam hconn s (TauCeti.unitToCircle 1))
    rw [TauCeti.unitToCircle_one, O.horizCoreCurveParam_one, O.horizCircleProj_squareMap, mul_one,
      circle_exp_two_pi_mul_nat, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, Circle.exp_zero]
  · set k := Nat.floor ((L : ℝ) * t)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast O.horizStreetLength_pos s
    have hkL : k < L := (Nat.floor_lt (mul_nonneg hLpos.le t.2.1)).mpr (by nlinarith)
    have hlo : (k : ℝ) ≤ (L : ℝ) * t := Nat.floor_le (mul_nonneg hLpos.le t.2.1)
    have hhi : (L : ℝ) * t ≤ k + 1 := (Nat.lt_floor_add_one _).le
    change Circle.exp (2 * Real.pi * ((L : ℝ) * t)) =
      O.horizCircleProj hconn (O.horizCoreCurveParam hconn s (TauCeti.unitToCircle t))
    rw [O.horizCoreCurveParam_unitToCircle_of_strip hconn s hkL hlo hhi,
      O.horizCircleProj_squareMap]
    dsimp only
    rw [Circle.exp_eq_exp]
    exact ⟨k, by push_cast; ring⟩

/-- Every horizontal core curve `O.horizCoreCurve hconn s` is an essential simple closed curve in
`O.Surface hconn`. -/
theorem isEssentialSimpleClosedCurve_horizCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) :
    TopologicalSpace.IsEssentialSimpleClosedCurve (O.horizCoreCurve hconn s) := by
  refine TopologicalSpace.isEssentialSimpleClosedCurve_of_circleDegree_ne_zero
    (p := O.horizCircleProj hconn) (O.horizCoreCurveParam hconn s) ?_
  rw [O.circleDegree_horizCircleProj_horizCoreCurve hconn s]
  exact_mod_cast (O.horizStreetLength_pos s).ne'

/-- The vertical core curve `O.vertCoreCurve hconn s` projects along `O.vertCircleProj hconn` with
mapping degree equal to the vertical street length `O.vertStreetLength s`. -/
theorem circleDegree_vertCircleProj_vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) :
    (TopologicalSpace.circleRestrict (O.vertCircleProj hconn)
      (O.vertCoreCurveParam hconn s)).circleDegree = (O.vertStreetLength s : ℤ) := by
  set M := O.vertStreetLength s
  let γ := (vertLoop O hconn s).map (O.vertCircleProj hconn).continuous
  have heq : TopologicalSpace.circleRestrict (O.vertCircleProj hconn)
      (O.vertCoreCurveParam hconn s) = γ.toCircle := by
    ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [TopologicalSpace.circleRestrict_apply, γ.toCircle_unitToCircle]; rfl
  rw [heq, ContinuousMap.circleDegree_toCircle]
  refine Circle.degree_eq_of_sub_eq γ (θ := fun t : I ↦ 2 * Real.pi * ((M : ℝ) * t))
    (by fun_prop) (fun t ↦ ?_) (by simp; ring)
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · have ht1' : t = 1 := Subtype.ext ht1
    rw [ht1']
    change Circle.exp (2 * Real.pi * ((M : ℝ) * 1)) =
      O.vertCircleProj hconn (O.vertCoreCurveParam hconn s (TauCeti.unitToCircle 1))
    rw [TauCeti.unitToCircle_one, O.vertCoreCurveParam_one, O.vertCircleProj_squareMap, mul_one,
      circle_exp_two_pi_mul_nat, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, Circle.exp_zero]
  · set k := Nat.floor ((M : ℝ) * t)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s
    have hkM : k < M := (Nat.floor_lt (mul_nonneg hMpos.le t.2.1)).mpr (by nlinarith)
    have hlo : (k : ℝ) ≤ (M : ℝ) * t := Nat.floor_le (mul_nonneg hMpos.le t.2.1)
    have hhi : (M : ℝ) * t ≤ k + 1 := (Nat.lt_floor_add_one _).le
    change Circle.exp (2 * Real.pi * ((M : ℝ) * t)) =
      O.vertCircleProj hconn (O.vertCoreCurveParam hconn s (TauCeti.unitToCircle t))
    rw [O.vertCoreCurveParam_unitToCircle_of_strip hconn s hkM hlo hhi,
      O.vertCircleProj_squareMap]
    dsimp only
    rw [Circle.exp_eq_exp]
    exact ⟨k, by push_cast; ring⟩

/-- Every vertical core curve `O.vertCoreCurve hconn s` is an essential simple closed curve in
`O.Surface hconn`. -/
theorem isEssentialSimpleClosedCurve_vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) :
    TopologicalSpace.IsEssentialSimpleClosedCurve (O.vertCoreCurve hconn s) := by
  refine TopologicalSpace.isEssentialSimpleClosedCurve_of_circleDegree_ne_zero
    (p := O.vertCircleProj hconn) (O.vertCoreCurveParam hconn s) ?_
  rw [O.circleDegree_vertCircleProj_vertCoreCurve hconn s]
  exact_mod_cast (O.vertStreetLength_pos s).ne'

/-- Exact set-level intersection of a horizontal and a vertical core curve: it consists precisely of
the face centers `O.surfaceFaceCenter hconn s'` of squares `s'` lying in both streets
`O.horizStreet s₁ ∩ O.vertStreet s₂`. -/
theorem horizCoreCurve_inter_vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s₁ s₂ : Sq) :
    O.horizCoreCurve hconn s₁ ∩ O.vertCoreCurve hconn s₂ =
      O.surfaceFaceCenter hconn '' (O.horizStreet s₁ ∩ O.vertStreet s₂) := by
  ext p; constructor
  · rintro ⟨⟨s', hs', u, rfl⟩, ⟨s'', hs'', v, heq⟩⟩
    have hu_eq : (u : ℝ) = halfUnit := circle_exp_two_pi_eq_of_mem_quarter u.2
      halfUnit_mem_quarter (by
        simpa [O.horizCircleProj_squareMap, halfUnit] using
          congrArg (O.horizCircleProj hconn) heq.symm)
    have hv_eq : (v : ℝ) = halfUnit := circle_exp_two_pi_eq_of_mem_quarter v.2
      halfUnit_mem_quarter (by
        simpa [O.vertCircleProj_squareMap, halfUnit] using congrArg (O.vertCircleProj hconn) heq)
    have hu : u = halfUnit := Subtype.ext hu_eq
    have hv : v = halfUnit := Subtype.ext hv_eq
    subst hu; subst hv
    have hs_eq : s'' = s' := (O.squareMap_eq_of_mem_interior hconn halfUnit_mem_open
      halfUnit_mem_open halfUnit_mem_open halfUnit_mem_open heq).1
    subst hs_eq
    exact ⟨s'', ⟨hs', hs''⟩, (O.squareMap_half_half hconn s'').symm⟩
  · rintro ⟨s', ⟨hs₁, hs₂⟩, rfl⟩
    rw [← O.squareMap_half_half hconn s']
    exact ⟨⟨s', hs₁, halfUnit, rfl⟩, ⟨s', hs₂, halfUnit, rfl⟩⟩

/-- Exact intersection cardinality `(O.horizCoreCurve hconn s₁ ∩ O.vertCoreCurve hconn s₂).encard =
(O.horizStreet s₁ ∩ O.vertStreet s₂).encard`. -/
theorem encard_horizCoreCurve_inter_vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s₁ s₂ : Sq) :
    (O.horizCoreCurve hconn s₁ ∩ O.vertCoreCurve hconn s₂).encard =
      (O.horizStreet s₁ ∩ O.vertStreet s₂).encard := by
  rw [O.horizCoreCurve_inter_vertCoreCurve hconn s₁ s₂,
    (O.surfaceFaceCenter_injective hconn).encard_image]

/-- The restriction of `(O.horizBicollar hconn s₁).circleProj` along the vertical core curve
`O.vertCoreCurveParam hconn s₂` has mapping degree equal to the number of squares in
`O.horizStreet s₁ ∩ O.vertStreet s₂`. -/
theorem circleDegree_horizBicollar_vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s₁ s₂ : Sq) :
    (TopologicalSpace.circleRestrict (O.horizBicollar hconn s₁).circleProj
      (O.vertCoreCurveParam hconn s₂)).circleDegree =
      ((O.horizStreet s₁ ∩ O.vertStreet s₂).ncard : ℤ) := by
  classical
  set b := O.horizBicollar hconn s₁
  set M := O.vertStreetLength s₂
  let γ := (vertLoop O hconn s₂).map b.circleProj.continuous
  have heq : TopologicalSpace.circleRestrict b.circleProj (O.vertCoreCurveParam hconn s₂) =
      γ.toCircle := by
    ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [TopologicalSpace.circleRestrict_apply, γ.toCircle_unitToCircle]; rfl
  rw [heq, ContinuousMap.circleDegree_toCircle, ← bicollarPrefixCount_eq_ncard O s₁ s₂]
  refine Circle.degree_eq_of_sub_eq γ (continuous_bicollarLift O s₁ s₂) (fun t ↦ ?_) ?_
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · have ht1' : t = 1 := Subtype.ext ht1
      rw [ht1']
      have h0 : bicollarLift O s₁ s₂ 1 = 2 * Real.pi * (bicollarPrefixCount O s₁ s₂ M : ℝ) := by
        dsimp only [bicollarLift]
        split_ifs with h <;> [rfl; exact absurd rfl h]
      rw [h0, circle_exp_two_pi_mul_nat]
      change 1 = b.circleProj (O.vertCoreCurveParam hconn s₂ (TauCeti.unitToCircle 1))
      rw [TauCeti.unitToCircle_one, O.vertCoreCurveParam_one]
      have hnot : O.squareMap hconn s₂ (halfUnit, 0) ∉ b.interior := by
        rw [O.mem_horizBicollar_interior_iff]
        rintro ⟨s', _, u', v', hv', heqv⟩
        have hv0 := circle_exp_two_pi_eq_of_mem_quarter (0 : I).2 hv' <| by
          simpa [O.vertCircleProj_squareMap] using congrArg (O.vertCircleProj hconn) heqv.symm
        change (0 : ℝ) = (v' : ℝ) at hv0
        linarith [hv'.1]
      exact (b.circleProj_apply_of_notMem_interior hnot).symm
    · set k := Nat.floor ((M : ℝ) * t)
      have hMpos : (0 : ℝ) < M := by exact_mod_cast O.vertStreetLength_pos s₂
      have hkM : k < M := (Nat.floor_lt (mul_nonneg hMpos.le t.2.1)).mpr (by nlinarith)
      have hlo : (k : ℝ) ≤ (M : ℝ) * t := Nat.floor_le (mul_nonneg hMpos.le t.2.1)
      have hhi : (M : ℝ) * t < k + 1 := Nat.lt_floor_add_one _
      rw [bicollarLift_eq_of_strip O s₁ s₂ hkM hlo hhi.le]
      change Circle.exp (2 * Real.pi * (bicollarPrefixCount O s₁ s₂ k : ℝ) +
          bicollarStepAngle O s₁ ((O.σb ^ k) s₂) ((M : ℝ) * t - k)) =
        b.circleProj (O.vertCoreCurveParam hconn s₂ (TauCeti.unitToCircle t))
      rw [O.vertCoreCurveParam_unitToCircle_of_strip hconn s₂ hkM hlo hhi.le, Circle.exp_add,
        circle_exp_two_pi_mul_nat, one_mul]
      set s' := (O.σb ^ k) s₂
      let v : I := ⟨(M : ℝ) * t - k, strip_coord_bounds k hlo hhi.le⟩
      have hsq_half : (⟨1 / 2, by norm_num, by norm_num⟩ : I) = halfUnit := rfl
      by_cases hmem : s' ∈ O.horizStreet s₁ ∧ (1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4)
      · have hang : bicollarStepAngle O s₁ s' v = 2 * Real.pi * (2 * (v : ℝ) - 1 / 2) := by
          dsimp [bicollarStepAngle]
          split_ifs with hs hv14 hv34
          · exfalso; linarith [hmem.2.1]
          · rfl
          · exfalso; exact hv34 hmem.2.2.le
          · exfalso; exact hs hmem.1
        rw [hang]
        let r : I := ⟨2 * (v : ℝ) - 1 / 2, by linarith [hmem.2.1], by linarith [hmem.2.2]⟩
        let c : O.horizCoreCurve hconn s₁ :=
          ⟨O.squareMap hconn s' (halfUnit, ⟨1 / 2, by norm_num, by norm_num⟩),
            ⟨s', hmem.1, halfUnit, rfl⟩⟩
        have hbc : b (c, r) = O.squareMap hconn s' (halfUnit, v) := by
          dsimp only [b, c]
          rw [O.horizBicollar_apply_squareMap hconn s₁ s' hmem.1 halfUnit r]
          exact congrArg (O.squareMap hconn s')
            (Prod.ext rfl (Subtype.ext (by dsimp [r]; ring)))
        change Circle.exp (2 * Real.pi * (2 * (v : ℝ) - 1 / 2)) =
          b.circleProj (O.squareMap hconn s' (⟨1 / 2, by norm_num, by norm_num⟩, v))
        rw [hsq_half, ← hbc, b.circleProj_apply_collar, TauCeti.unitToCircle_apply]
      · have hnot : O.squareMap hconn s' (halfUnit, v) ∉ b.interior := by
          rw [O.mem_horizBicollar_interior_iff]
          rintro ⟨s'', hs'', u'', v'', hv'', heqv⟩
          have hv_eq : (v : ℝ) = v'' := circle_exp_two_pi_eq_of_mem_quarter v.2 hv'' <| by
            simpa [O.vertCircleProj_squareMap] using congrArg (O.vertCircleProj hconn) heqv.symm
          have hv_mem : 1 / 4 < (v : ℝ) ∧ (v : ℝ) < 3 / 4 := by rw [hv_eq]; exact hv''
          have hu'' : 0 < (u'' : ℝ) ∧ (u'' : ℝ) < 1 := by
            have hueq : (u'' : ℝ) = halfUnit := circle_exp_two_pi_eq_of_mem_quarter u''.2
              halfUnit_mem_quarter <| by
                simpa [O.horizCircleProj_squareMap, halfUnit] using
                  congrArg (O.horizCircleProj hconn) heqv
            rw [hueq]; exact halfUnit_mem_open
          have hs_eq : s' = s'' := (O.squareMap_eq_of_mem_interior hconn halfUnit_mem_open
            ⟨by linarith [hv_mem.1], by linarith [hv_mem.2]⟩ hu''
            ⟨by linarith [hv''.1], by linarith [hv''.2]⟩ heqv.symm).1
          exact hmem ⟨hs_eq ▸ hs'', hv_mem⟩
        change Circle.exp (bicollarStepAngle O s₁ s' v) =
          b.circleProj (O.squareMap hconn s' (⟨1 / 2, by norm_num, by norm_num⟩, v))
        rw [hsq_half, b.circleProj_apply_of_notMem_interior hnot]
        dsimp [bicollarStepAngle]
        split_ifs with hs' hv14 hv34
        · simp
        · have hv_eq : (v : ℝ) = 3 / 4 := by
            by_contra hne
            exact hmem ⟨hs', not_le.mp hv14, lt_of_le_of_ne hv34 hne⟩
          rw [hv_eq]
          convert Circle.exp_two_pi using 2
          ring
        · simp [Circle.exp_two_pi]
        · simp
  · have h1 : bicollarLift O s₁ s₂ 1 =
        2 * Real.pi * (bicollarPrefixCount O s₁ s₂ (O.vertStreetLength s₂) : ℝ) := by
      dsimp only [bicollarLift]
      split_ifs with h <;> [rfl; exact absurd rfl h]
    have h0 : bicollarLift O s₁ s₂ 0 = 0 := by
      have hb0 := bicollarLift_eq_of_strip O s₁ s₂ (O.vertStreetLength_pos s₂) (t := 0)
        (by rw [show ((0 : I) : ℝ) = 0 from rfl]; norm_num)
        (by rw [show ((0 : I) : ℝ) = 0 from rfl]; norm_num)
      rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, Nat.cast_zero, sub_zero,
        bicollarStepAngle_zero] at hb0
      simpa [bicollarPrefixCount] using hb0
    rw [h1, h0, sub_zero, mul_comm]; push_cast; rfl

/-- **Exact geometric intersection number on any connected finite origami**: for any squares
`s₁, s₂ : Sq`, the geometric intersection number between the horizontal core curve of `s₁` and the
vertical core curve of `s₂` equals `|(O.horizStreet s₁ ∩ O.vertStreet s₂)|`. -/
theorem geomIntersectionNum_horizCoreCurve_vertCoreCurve (O : Origami Sq) (hconn : O.IsConnected)
    (s₁ s₂ : Sq) :
    TopologicalSpace.geomIntersectionNum
        (TopologicalSpace.EssentialCurveClass.mk (O.horizCoreCurve hconn s₁)
          (O.isEssentialSimpleClosedCurve_horizCoreCurve hconn s₁))
        (TopologicalSpace.EssentialCurveClass.mk (O.vertCoreCurve hconn s₂)
          (O.isEssentialSimpleClosedCurve_vertCoreCurve hconn s₂)) =
      (O.horizStreet s₁ ∩ O.vertStreet s₂).encard := by
  classical
  have hdeg := O.circleDegree_horizBicollar_vertCoreCurve hconn s₁ s₂
  have hnatAbs : (TopologicalSpace.circleRestrict (O.horizBicollar hconn s₁).circleProj
      (O.vertCoreCurveParam hconn s₂)).circleDegree.natAbs =
      (O.horizStreet s₁ ∩ O.vertStreet s₂).ncard := by
    rw [hdeg, Int.natAbs_natCast]
  have hfin : (O.horizStreet s₁ ∩ O.vertStreet s₂).Finite := Set.toFinite _
  have hencard_eq : (O.horizCoreCurve hconn s₁ ∩ O.vertCoreCurve hconn s₂).encard =
      ((TopologicalSpace.circleRestrict (O.horizBicollar hconn s₁).circleProj
        (O.vertCoreCurveParam hconn s₂)).circleDegree.natAbs : ℕ∞) := by
    rw [O.encard_horizCoreCurve_inter_vertCoreCurve hconn s₁ s₂, hnatAbs, hfin.cast_ncard_eq]
  rw [(O.horizBicollar hconn s₁).geomIntersectionNum_eq_of_encard_le
    (O.isEssentialSimpleClosedCurve_horizCoreCurve hconn s₁)
    (O.isEssentialSimpleClosedCurve_vertCoreCurve hconn s₂)
    (O.vertCoreCurveParam hconn s₂) hencard_eq.le, ← hencard_eq,
    O.encard_horizCoreCurve_inter_vertCoreCurve hconn s₁ s₂]

/-- **Single-cylinder geometric intersection theorem**: if both `O.σa` and `O.σb` act as single
cycles on `Set.univ`, then the horizontal and vertical core curves intersect minimally in
`Fintype.card Sq` points: `i([α], [β]) = |Sq|`. -/
theorem geomIntersectionNum_horizCoreCurve_vertCoreCurve_of_isCycleOn (O : Origami Sq)
    (hconn : O.IsConnected) (ha : O.σa.IsCycleOn (Set.univ : Set Sq))
    (hb : O.σb.IsCycleOn (Set.univ : Set Sq)) (s₁ s₂ : Sq) :
    TopologicalSpace.geomIntersectionNum
        (TopologicalSpace.EssentialCurveClass.mk (O.horizCoreCurve hconn s₁)
          (O.isEssentialSimpleClosedCurve_horizCoreCurve hconn s₁))
        (TopologicalSpace.EssentialCurveClass.mk (O.vertCoreCurve hconn s₂)
          (O.isEssentialSimpleClosedCurve_vertCoreCurve hconn s₂)) =
      (Fintype.card Sq : ℕ∞) := by
  have huniv_a : O.horizStreet s₁ = Set.univ := by
    ext s'; simp only [mem_horizStreet_iff, mem_univ, iff_true]
    exact ha.2 (mem_univ s₁) (mem_univ s')
  have huniv_b : O.vertStreet s₂ = Set.univ := by
    ext s'; simp only [mem_vertStreet_iff, mem_univ, iff_true]
    exact hb.2 (mem_univ s₂) (mem_univ s')
  rw [O.geomIntersectionNum_horizCoreCurve_vertCoreCurve hconn s₁ s₂, huniv_a, huniv_b,
    inter_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card]

end EssentialityAndIntersection

/-! ### 3. Concrete Genus-$1$, Genus-$2$, and Genus-$3$ Single-Cylinder Witnesses -/

section Witnesses

/-- Horizontal $4$-cycle $(0, 1, 2, 3)$ on `Fin 4`. -/
def fourSquareGenusTwoσa : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

/-- Vertical $4$-cycle $(0, 1, 3, 2)$ on `Fin 4`. -/
def fourSquareGenusTwoσb : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

/-- A $4$-square genus-$2$ $(1, 1)$ origami on `Fin 4` in stratum $\mathcal{H}(2)$ with two
vertices (`{0, 2, 3}` of ramification $3$ and `{1}` of ramification $1$) and both `σa` and `σb`
single $4$-cycles. -/
def fourSquareGenusTwo : Origami (Fin 4) :=
  ⟨fourSquareGenusTwoσa, fourSquareGenusTwoσb⟩

lemma isCycleOn_univ_fourSquareGenusTwoσa :
    fourSquareGenusTwo.σa.IsCycleOn (Set.univ : Set (Fin 4)) := by
  refine ⟨fourSquareGenusTwo.σa.bijective.bijOn_univ, fun x _ y _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
      exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩

lemma isCycleOn_univ_fourSquareGenusTwoσb :
    fourSquareGenusTwo.σb.IsCycleOn (Set.univ : Set (Fin 4)) := by
  refine ⟨fourSquareGenusTwo.σb.bijective.bijOn_univ, fun x _ y _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
      exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩

/-- `fourSquareGenusTwo` is connected. -/
theorem isConnected_fourSquareGenusTwo : fourSquareGenusTwo.IsConnected := by
  rw [fourSquareGenusTwo.isConnected_iff]
  refine ⟨⟨0⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := isCycleOn_univ_fourSquareGenusTwoσa.2 (Set.mem_univ s₁) (Set.mem_univ s₂)
  exact ⟨⟨fourSquareGenusTwo.σa ^ k, Subgroup.zpow_mem _
    fourSquareGenusTwo.σa_mem_monodromySubgroup k⟩, hk⟩

/-- `fourSquareGenusTwo` has `2` vertices (`{0, 2, 3}` and `{1}`). -/
@[simp]
lemma card_vertices_fourSquareGenusTwo : Fintype.card fourSquareGenusTwo.Vertices = 2 := by
  have hrel : ∀ s : Fin 4, fourSquareGenusTwo.vertexMk s =
      if s = 1 then fourSquareGenusTwo.vertexMk 1 else fourSquareGenusTwo.vertexMk 0 := by
    intro s
    fin_cases s <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        fourSquareGenusTwo.vertexMk_eq_iff] <;>
      first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  have hne : fourSquareGenusTwo.vertexMk 0 ≠ fourSquareGenusTwo.vertexMk 1 := by
    rw [ne_eq, fourSquareGenusTwo.vertexMk_eq_iff]
    rintro ⟨k, hk⟩
    have h3 : fourSquareGenusTwo.cornerPerm ^ (3 : ℤ) = 1 := by ext x; fin_cases x <;> decide
    have hm : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
    rw [hm, zpow_add, zpow_mul, h3, one_zpow, one_mul] at hk
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
    have hlt : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
      rw [h] at hk <;> exact absurd hk (by decide)
  let e : fourSquareGenusTwo.Vertices ≃ Bool :=
    { toFun := fun v ↦ by classical exact decide (v = fourSquareGenusTwo.vertexMk 1)
      invFun := fun b ↦ if b then fourSquareGenusTwo.vertexMk 1 else fourSquareGenusTwo.vertexMk 0
      left_inv := fun v ↦ by
        classical obtain ⟨s, rfl⟩ := fourSquareGenusTwo.vertexMk_surjective v
        rw [hrel s]; split_ifs <;> simp [hne]
      right_inv := fun b ↦ by classical cases b <;> simp [hne] }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- `fourSquareGenusTwo` has genus `2`. -/
@[simp]
theorem genus_fourSquareGenusTwo : fourSquareGenusTwo.genus = 2 := by
  rw [fourSquareGenusTwo.genus_of_nonempty, Fintype.card_fin, card_vertices_fourSquareGenusTwo]

/-- Horizontal $5$-cycle $(0, 1, 2, 3, 4)$ on `Fin 5`. -/
def fiveSquareGenusThreeσa : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩

/-- Vertical $5$-cycle $(0, 1, 3, 4, 2)$ on `Fin 5`. -/
def fiveSquareGenusThreeσb : Equiv.Perm (Fin 5) :=
  ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩

/-- A $5$-square single-vertex genus-$3$ $(1, 1)$ origami on `Fin 5` in stratum $\mathcal{H}(4)$
with `cornerPerm = (0, 3, 1, 2, 4)` and both `σa` and `σb` single $5$-cycles. -/
def fiveSquareGenusThree : Origami (Fin 5) :=
  ⟨fiveSquareGenusThreeσa, fiveSquareGenusThreeσb⟩

lemma isCycleOn_univ_fiveSquareGenusThreeσa :
    fiveSquareGenusThree.σa.IsCycleOn (Set.univ : Set (Fin 5)) := by
  refine ⟨fiveSquareGenusThree.σa.bijective.bijOn_univ, fun x _ y _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩

lemma isCycleOn_univ_fiveSquareGenusThreeσb :
    fiveSquareGenusThree.σb.IsCycleOn (Set.univ : Set (Fin 5)) := by
  refine ⟨fiveSquareGenusThree.σb.bijective.bijOn_univ, fun x _ y _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩

/-- `fiveSquareGenusThree` is connected. -/
theorem isConnected_fiveSquareGenusThree : fiveSquareGenusThree.IsConnected := by
  rw [fiveSquareGenusThree.isConnected_iff]
  refine ⟨⟨0⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := isCycleOn_univ_fiveSquareGenusThreeσa.2 (Set.mem_univ s₁) (Set.mem_univ s₂)
  exact ⟨⟨fiveSquareGenusThree.σa ^ k, Subgroup.zpow_mem _
    fiveSquareGenusThree.σa_mem_monodromySubgroup k⟩, hk⟩

/-- `fiveSquareGenusThree` has a single vertex (`|V| = 1`). -/
@[simp]
lemma card_vertices_fiveSquareGenusThree : Fintype.card fiveSquareGenusThree.Vertices = 1 := by
  have hsub : Subsingleton fiveSquareGenusThree.Vertices := by
    refine ⟨fun v₁ v₂ ↦ ?_⟩
    obtain ⟨s₁, rfl⟩ := fiveSquareGenusThree.vertexMk_surjective v₁
    obtain ⟨s₂, rfl⟩ := fiveSquareGenusThree.vertexMk_surjective v₂
    rw [fiveSquareGenusThree.vertexMk_eq_iff]
    fin_cases s₁ <;> fin_cases s₂ <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
        exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
  exact Fintype.card_eq_one_iff.mpr ⟨fiveSquareGenusThree.vertexMk 0, fun v ↦ hsub.elim v _⟩

/-- `fiveSquareGenusThree` has genus `3`. -/
@[simp]
theorem genus_fiveSquareGenusThree : fiveSquareGenusThree.genus = 3 := by
  rw [fiveSquareGenusThree.genus_of_nonempty, Fintype.card_fin, card_vertices_fiveSquareGenusThree]

/-- On `Origami.trivial` (genus `1`), the canonical horizontal and vertical core curves have
geometric intersection number `1`. -/
theorem geomIntersectionNum_horizCoreCurve_vertCoreCurve_trivial :
    TopologicalSpace.geomIntersectionNum
        (TopologicalSpace.EssentialCurveClass.mk (trivial.horizCoreCurve isConnected_trivial ())
          (trivial.isEssentialSimpleClosedCurve_horizCoreCurve isConnected_trivial ()))
        (TopologicalSpace.EssentialCurveClass.mk (trivial.vertCoreCurve isConnected_trivial ())
          (trivial.isEssentialSimpleClosedCurve_vertCoreCurve isConnected_trivial ())) = 1 := by
  have ha : trivial.σa.IsCycleOn (Set.univ : Set Unit) :=
    ⟨trivial.σa.bijective.bijOn_univ, fun _ _ _ _ ↦ ⟨0, rfl⟩⟩
  have hb : trivial.σb.IsCycleOn (Set.univ : Set Unit) :=
    ⟨trivial.σb.bijective.bijOn_univ, fun _ _ _ _ ↦ ⟨0, rfl⟩⟩
  simpa using trivial.geomIntersectionNum_horizCoreCurve_vertCoreCurve_of_isCycleOn
    isConnected_trivial ha hb () ()

/-- On `fourSquareGenusTwo` (genus `2`), the canonical horizontal and vertical core curves have
geometric intersection number `4`. -/
theorem geomIntersectionNum_horizCoreCurve_vertCoreCurve_fourSquareGenusTwo :
    TopologicalSpace.geomIntersectionNum
        (TopologicalSpace.EssentialCurveClass.mk
          (fourSquareGenusTwo.horizCoreCurve isConnected_fourSquareGenusTwo 0)
          (fourSquareGenusTwo.isEssentialSimpleClosedCurve_horizCoreCurve
            isConnected_fourSquareGenusTwo 0))
        (TopologicalSpace.EssentialCurveClass.mk
          (fourSquareGenusTwo.vertCoreCurve isConnected_fourSquareGenusTwo 0)
          (fourSquareGenusTwo.isEssentialSimpleClosedCurve_vertCoreCurve
            isConnected_fourSquareGenusTwo 0)) = 4 := by
  simpa using fourSquareGenusTwo.geomIntersectionNum_horizCoreCurve_vertCoreCurve_of_isCycleOn
    isConnected_fourSquareGenusTwo isCycleOn_univ_fourSquareGenusTwoσa
    isCycleOn_univ_fourSquareGenusTwoσb 0 0

/-- On `fiveSquareGenusThree` (genus `3`), the canonical horizontal and vertical core curves have
geometric intersection number `5`. -/
theorem geomIntersectionNum_horizCoreCurve_vertCoreCurve_fiveSquareGenusThree :
    TopologicalSpace.geomIntersectionNum
        (TopologicalSpace.EssentialCurveClass.mk
          (fiveSquareGenusThree.horizCoreCurve isConnected_fiveSquareGenusThree 0)
          (fiveSquareGenusThree.isEssentialSimpleClosedCurve_horizCoreCurve
            isConnected_fiveSquareGenusThree 0))
        (TopologicalSpace.EssentialCurveClass.mk
          (fiveSquareGenusThree.vertCoreCurve isConnected_fiveSquareGenusThree 0)
          (fiveSquareGenusThree.isEssentialSimpleClosedCurve_vertCoreCurve
            isConnected_fiveSquareGenusThree 0)) = 5 := by
  simpa using fiveSquareGenusThree.geomIntersectionNum_horizCoreCurve_vertCoreCurve_of_isCycleOn
    isConnected_fiveSquareGenusThree isCycleOn_univ_fiveSquareGenusThreeσa
    isCycleOn_univ_fiveSquareGenusThreeσb 0 0

end Witnesses

end Origami
end Dynamics
