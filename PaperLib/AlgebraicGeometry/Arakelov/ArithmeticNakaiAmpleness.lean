module

public import PaperLib.AlgebraicGeometry.Arakelov.GilletSouleAsymptotic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Zhang's Arithmetic Nakai–Moishezon Criterion and Small-Section Ampleness

Theorem 4.2 of S. Zhang (*Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8
(1995), 187–221) proves the arithmetic Nakai–Moishezon criterion for a regular projective
arithmetic variety $\mathcal{X} \to \mathrm{Spec}\,\mathcal{O}_F$ ($d \ge 1$) and relatively ample
positively metrized $\overline{\mathcal{L}}$: every horizontal integral closed subscheme
$\mathcal{Y} \subseteq \mathcal{X}$ has strictly positive arithmetic intersection height
$(\overline{\mathcal{L}}^{\dim \mathcal{Y}} \cdot \mathcal{Y}) > 0$ iff $H^0(\mathcal{X},
m\overline{\mathcal{L}})$ is spanned over $\mathbb{Z}$ by sections of supremum norm $< 1$ for all
sufficiently large $m$.

This module formalizes small-section generation, lattice coordinate rounding, finite-generator
radius contraction, essential-minimum positivity, Sylvester–Frobenius semigroup permanence, both
directions of Zhang's criterion over `AlgebraicGeometry.Arakelov.GilletSouleAsymptotic`, projective
and coordinate-flag realizations ($d = 2, 3$), and the big-but-not-ample threefold counterexample.
-/

@[expose] public section

open Filter Topology Asymptotics MeasureTheory Real Module Metric NumberField
open scoped NNReal ENNReal Pointwise nonZeroDivisors

namespace AlgebraicGeometry.Arakelov

/-! ### Part 1: Small-Section Generation, Lattice Rounding, and Essential Minimum Positivity -/

section SmallSectionsAndRounding

/-- The set $\{s \in \Lambda \mid \|s\| < R\}$ of sections in `Λ` of norm strictly below `R`. -/
def smallSectionSet {E : Type*} [SeminormedAddCommGroup E]
    (Λ : Submodule ℤ E) (R : ℝ) : Set E :=
  {s : E | s ∈ Λ ∧ ‖s‖ < R}

/-- Membership characterization for `smallSectionSet Λ R`. -/
@[scoped simp]
theorem mem_smallSectionSet_iff {E : Type*} [SeminormedAddCommGroup E]
    (Λ : Submodule ℤ E) (R : ℝ) (s : E) :
    s ∈ smallSectionSet Λ R ↔ s ∈ Λ ∧ ‖s‖ < R := Iff.rfl

/-- Monotonicity of `smallSectionSet Λ R` in the radius `R`. -/
theorem smallSectionSet_mono {E : Type*} [SeminormedAddCommGroup E]
    (Λ : Submodule ℤ E) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    smallSectionSet Λ R₁ ⊆ smallSectionSet Λ R₂ :=
  fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hR⟩

/-- `Λ` is generated over `ℤ` by sections of norm strictly less than `R`. -/
def IsSmallSectionGeneratedAt {E : Type*} [SeminormedAddCommGroup E]
    (Λ : Submodule ℤ E) (R : ℝ) : Prop :=
  Submodule.span ℤ (smallSectionSet Λ R) = Λ

/-- Definitional characterization of `IsSmallSectionGeneratedAt`. -/
@[scoped simp]
theorem isSmallSectionGeneratedAt_iff {E : Type*} [SeminormedAddCommGroup E]
    (Λ : Submodule ℤ E) (R : ℝ) :
    IsSmallSectionGeneratedAt Λ R ↔ Submodule.span ℤ (smallSectionSet Λ R) = Λ := Iff.rfl

/-- Increasing the norm threshold preserves `IsSmallSectionGeneratedAt`. -/
theorem isSmallSectionGeneratedAt_mono {E : Type*} [SeminormedAddCommGroup E]
    {Λ : Submodule ℤ E} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hgen : IsSmallSectionGeneratedAt Λ R₁) :
    IsSmallSectionGeneratedAt Λ R₂ := by
  rw [isSmallSectionGeneratedAt_iff] at hgen ⊢
  exact le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1)
    (hgen.symm.le.trans (Submodule.span_mono (smallSectionSet_mono Λ hR)))

/-- Non-vanishing of a `ℤ`-linear map on `Λ` forces non-vanishing on `smallSectionSet Λ R`. -/
theorem exists_mem_smallSectionSet_map_ne_zero {E F : Type*}
    [SeminormedAddCommGroup E] [AddCommGroup F] {Λ : Submodule ℤ E} {R : ℝ}
    (hgen : IsSmallSectionGeneratedAt Λ R) (f : E →ₗ[ℤ] F) (hne : ∃ x ∈ Λ, f x ≠ 0) :
    ∃ s ∈ Λ, ‖s‖ < R ∧ f s ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hne
  by_contra hall
  push Not at hall
  rw [← hgen] at hx
  have hx_ker : x ∈ LinearMap.ker f :=
    (Submodule.span_le.mpr fun s (hs : s ∈ smallSectionSet Λ R) ↦ hall s hs.1 hs.2) hx
  exact hfx hx_ker

/-- Eventual small-section generation (`‖s‖ < 1` for all sufficiently large twists `m`). -/
def IsEventuallySmallGenerated {E : ℕ → Type*} [∀ m, SeminormedAddCommGroup (E m)]
    (Λ : ∀ m, Submodule ℤ (E m)) : Prop :=
  ∀ᶠ m in atTop, IsSmallSectionGeneratedAt (Λ m) 1

/-- Definitional characterization of `IsEventuallySmallGenerated`. -/
@[scoped simp]
theorem isEventuallySmallGenerated_iff {E : ℕ → Type*} [∀ m, SeminormedAddCommGroup (E m)]
    (Λ : ∀ m, Submodule ℤ (E m)) :
    IsEventuallySmallGenerated Λ ↔ ∀ᶠ m in atTop, IsSmallSectionGeneratedAt (Λ m) 1 := Iff.rfl

/-- **Lattice Coordinate-Rounding Theorem**: if `smallSectionSet Λ δ` (`0 < δ`) spans `E` over `ℝ`,
then `smallSectionSet Λ (max 1 (latticeRank E) * δ)` generates `Λ` over `ℤ`. -/
theorem isSmallSectionGeneratedAt_of_span_real_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) {δ : ℝ} (hδ : 0 < δ)
    (hspan : Submodule.span ℝ (smallSectionSet Λ δ) = ⊤) :
    IsSmallSectionGeneratedAt Λ (max 1 (latticeRank E : ℝ) * δ) := by
  let R : ℝ := max 1 (latticeRank E : ℝ) * δ
  have hδR : δ ≤ R := by
    simpa [R] using mul_le_mul_of_nonneg_right (le_max_left 1 (latticeRank E : ℝ)) hδ.le
  have hrk : (latticeRank E : ℝ) * δ ≤ R :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  rw [isSmallSectionGeneratedAt_iff]
  refine le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1) fun x hx ↦ ?_
  let b₀ := Basis.ofSpan (K := ℝ) (V := E) hspan.ge
  let ftype := FiniteDimensional.fintypeBasisIndex b₀
  let b : Basis (Fin (latticeRank E)) ℝ E := b₀.reindex <|
    @Fintype.equivFinOfCardEq _ ftype (latticeRank E)
      (by rw [latticeRank_def, @Module.finrank_eq_card_basis ℝ E _ _ _ _ _ ftype b₀])
  have hb_sub : Set.range b ⊆ smallSectionSet Λ δ :=
    Basis.range_reindex b₀ _ ▸ Basis.ofSpan_subset hspan.ge
  let n : Fin (latticeRank E) → ℤ := fun i ↦ ⌊b.repr x i⌋
  let y : E := ∑ i : Fin (latticeRank E), n i • b i
  let r : E := x - y
  have hy_span : y ∈ Submodule.span ℤ (smallSectionSet Λ R) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (n i)
      (Submodule.subset_span (smallSectionSet_mono Λ hδR (hb_sub ⟨i, rfl⟩)))
  have hr_Λ : r ∈ Λ :=
    Λ.sub_mem hx (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (n i) (hb_sub ⟨i, rfl⟩).1)
  have hr_eq : r = ∑ i : Fin (latticeRank E), Int.fract (b.repr x i) • b i := by
    dsimp only [r, y]
    conv_lhs => rw [(b.sum_repr x).symm]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Int.fract, sub_smul, Int.cast_smul_eq_zsmul]
  have hr_norm : ‖r‖ < R := by
    rcases isEmpty_or_nonempty (Fin (latticeRank E)) with _ | _
    · simp only [hr_eq, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      exact lt_of_lt_of_le hδ hδR
    · have hterm_lt : ∀ i ∈ (Finset.univ : Finset (Fin (latticeRank E))),
          ‖Int.fract (b.repr x i) • b i‖ < δ := fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans_lt
          (hb_sub ⟨i, rfl⟩).2
      calc
        ‖r‖ ≤ ∑ i : Fin (latticeRank E), ‖Int.fract (b.repr x i) • b i‖ :=
          (congrArg norm hr_eq).le.trans (norm_sum_le _ _)
        _ < ∑ _ : Fin (latticeRank E), δ :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm_lt
        _ = (latticeRank E : ℝ) * δ := by simp [nsmul_eq_mul]
        _ ≤ R := hrk
  rw [← add_sub_cancel y x]
  exact Submodule.add_mem _ hy_span (Submodule.subset_span ⟨hr_Λ, hr_norm⟩)

/-- **Finite-Generator Strict Radius Contraction**: for any discrete `ℤ`-submodule `Λ` in a
finite-dimensional normed space `E`, generation by `‖s‖ < 1` upgrades to some `0 < R < 1`. -/
theorem exists_lt_one_isSmallSectionGeneratedAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (hgen : IsSmallSectionGeneratedAt Λ 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ IsSmallSectionGeneratedAt Λ R := by
  classical
  obtain ⟨T, hT⟩ := (inferInstance : Module.Finite ℤ Λ).fg_top
  choose S hS_sub hS_mem using fun t : Λ ↦
    Submodule.mem_span_finite_of_mem_span (((isSmallSectionGeneratedAt_iff Λ 1).mp hgen).ge t.2)
  let U : Finset E := T.biUnion S
  have hU_sub : (U : Set E) ⊆ smallSectionSet Λ 1 := fun u hu ↦ by
    obtain ⟨t, _, hut⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    exact hS_sub t hut
  have hU_span : Submodule.span ℤ (U : Set E) = Λ := by
    refine le_antisymm (Submodule.span_le.mpr fun u hu ↦ (hU_sub hu).1) fun x hx ↦ ?_
    have hx_map : x ∈ Submodule.map Λ.subtype (Submodule.span ℤ (T : Set Λ)) :=
      Submodule.mem_map.mpr ⟨⟨x, hx⟩, hT.ge Submodule.mem_top, rfl⟩
    rw [Submodule.map_span] at hx_map
    refine (Submodule.span_le.mpr ?_) hx_map
    rintro _ ⟨t, htT, rfl⟩
    exact Submodule.span_mono
      (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, htT, hz⟩)) (hS_mem t)
  rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
  · refine ⟨1 / 2, by norm_num, by norm_num, (isSmallSectionGeneratedAt_iff _ _).mpr ?_⟩
    exact le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1) (by simp [← hU_span, hU_emp])
  · let M : ℝ := U.sup' hU_ne fun u ↦ ‖u‖
    have hM_lt : M < 1 :=
      (Finset.sup'_lt_iff hU_ne).mpr fun u hu ↦ (hU_sub (Finset.mem_coe.mpr hu)).2
    have hM_nn : 0 ≤ M :=
      (norm_nonneg hU_ne.choose).trans (Finset.le_sup' (fun u ↦ ‖u‖) hU_ne.choose_spec)
    refine ⟨(M + 1) / 2, by linarith, by linarith, (isSmallSectionGeneratedAt_iff _ _).mpr ?_⟩
    refine le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1)
      (hU_span.symm.le.trans (Submodule.span_mono fun u hu ↦ ⟨(hU_sub hu).1, ?_⟩))
    linarith [Finset.le_sup' (fun z ↦ ‖z‖) (Finset.mem_coe.mp hu)]

/-- **Zhang's Essential / Absolute Minimum Positivity** (Zhang 1995, Cor. 4.3): if discrete `Λ` at
twist `1 ≤ m` is small-section generated (`‖s‖ < 1`), and every `P : Pt` admits a `ℤ`-linear
evaluation `evalPt P` non-vanishing on `Λ` with `-log ‖s‖ ≤ m * heightPt P` when `evalPt P s ≠ 0`,
then there exists `0 < c₀` with `c₀ ≤ heightPt P` uniformly for all `P : Pt`. -/
theorem exists_pos_lower_bound_height_of_smallGenerated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {m : ℕ} (hm : 1 ≤ m) (hgen : IsSmallSectionGeneratedAt Λ 1)
    {Pt : Type*} {V : Pt → Type*} [∀ P, AddCommGroup (V P)]
    (evalPt : ∀ P : Pt, E →ₗ[ℤ] V P) (heightPt : Pt → ℝ)
    (hnonvan : ∀ P : Pt, ∃ x ∈ Λ, evalPt P x ≠ 0)
    (hprod : ∀ P : Pt, ∀ s ∈ Λ, evalPt P s ≠ 0 → -log ‖s‖ ≤ (m : ℝ) * heightPt P) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ P : Pt, c₀ ≤ heightPt P := by
  obtain ⟨R, hR_pos, hR_lt, hgenR⟩ := exists_lt_one_isSmallSectionGeneratedAt Λ hgen
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨-log R / (m : ℝ), div_pos (neg_pos.mpr (log_neg hR_pos hR_lt)) hm_pos, fun P ↦ ?_⟩
  obtain ⟨s, hs_mem, hs_lt, hs_ne⟩ :=
    exists_mem_smallSectionSet_map_ne_zero hgenR (evalPt P) (hnonvan P)
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr fun h0 ↦ hs_ne (by rw [h0, map_zero])
  rw [div_le_iff₀ hm_pos, mul_comm]
  exact (neg_le_neg (log_le_log hs_pos hs_lt.le)).trans (hprod P s hs_mem hs_ne)

end SmallSectionsAndRounding

/-! ### Part 2: Frobenius Coin Threshold and Tensor-Product Permanence of Arithmetic Ampleness -/

section SemigroupAndTensorPermanence

/-- **Sylvester–Frobenius Semigroup Threshold**: for coprime `1 ≤ p` and `1 ≤ q`, every integer
`m ≥ (p - 1) * (q - 1)` lies in the numerical semigroup `ℕ * p + ℕ * q`. -/
theorem exists_add_mul_of_coprime {p q m : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hm : (p - 1) * (q - 1) ≤ m) :
    ∃ a b : ℕ, m = a * p + b * q := by
  have hbez : (1 : ℤ) = (p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p q
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let u : ℤ := (m : ℤ) * p.gcdA q
  let az : ℤ := u % (q : ℤ)
  let kz : ℤ := u / (q : ℤ)
  have hdiv : az + (q : ℤ) * kz = u := Int.emod_add_mul_ediv u (q : ℤ)
  have haz_nonneg : 0 ≤ az := Int.emod_nonneg u hq_pos.ne'
  have haz_lt : az < (q : ℤ) := Int.emod_lt_of_pos u hq_pos
  let bz : ℤ := (m : ℤ) * p.gcdB q + (p : ℤ) * kz
  have hcomb : az * (p : ℤ) + bz * (q : ℤ) = (m : ℤ) := by
    calc
      az * (p : ℤ) + ((m : ℤ) * p.gcdB q + (p : ℤ) * kz) * (q : ℤ)
        = (p : ℤ) * (az + (q : ℤ) * kz) + (m : ℤ) * ((q : ℤ) * p.gcdB q) := by ring
      _ = (m : ℤ) * ((p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q) := by
        rw [hdiv]
        ring
      _ = (m : ℤ) := by rw [← hbez, mul_one]
  have hm_z : ((p : ℤ) - 1) * ((q : ℤ) - 1) ≤ (m : ℤ) := by
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub hq
    rw [← hp1, ← hq1, ← Nat.cast_mul]
    exact_mod_cast hm
  have hbz_nonneg : 0 ≤ bz := by
    have haz_le : az * (p : ℤ) ≤ ((q : ℤ) - 1) * (p : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hb_gt : -(q : ℤ) < bz * (q : ℤ) := by nlinarith
    by_contra hneg
    push Not at hneg
    linarith [mul_le_mul_of_nonneg_right (by omega : bz ≤ -1) hq_pos.le]
  refine ⟨az.toNat, bz.toNat, ?_⟩
  have hnat_z : ((az.toNat * p + bz.toNat * q : ℕ) : ℤ) = (m : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg haz_nonneg, Int.toNat_of_nonneg hbz_nonneg, hcomb]
  exact_mod_cast hnat_z.symm

/-- **Sharpness of the Sylvester–Frobenius Threshold**: for coprime `2 ≤ p` and `2 ≤ q`, the
Frobenius number `(p - 1) * (q - 1) - 1` cannot be written as `a * p + b * q`. -/
theorem not_exists_add_mul_frobenius_number {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    ¬ ∃ a b : ℕ, (p - 1) * (q - 1) - 1 = a * p + b * q := by
  rintro ⟨a, b, hab⟩
  have hsum : (a + 1) * p + (b + 1) * q = p * q := by
    have hpos : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
    have hab_z : (((p - 1) * (q - 1) - 1 : ℕ) : ℤ) = ((a * p + b * q : ℕ) : ℤ) :=
      congrArg Nat.cast hab
    rw [Int.ofNat_sub hpos, Nat.cast_mul, Int.ofNat_sub (by omega : 1 ≤ p),
      Int.ofNat_sub (by omega : 1 ≤ q)] at hab_z
    push_cast at hab_z
    have hsum_z : ((a + 1 : ℕ) : ℤ) * (p : ℤ) + ((b + 1 : ℕ) : ℤ) * (q : ℤ) =
        (p : ℤ) * (q : ℤ) := by
      push_cast
      nlinarith
    exact_mod_cast hsum_z
  have hdvd_mul : q ∣ (a + 1) * p := ⟨p - (b + 1), by
    have hle : b + 1 ≤ p := by nlinarith
    zify [hle] at hsum ⊢
    linarith⟩
  have hq_le : q ≤ a + 1 :=
    Nat.le_of_dvd (Nat.succ_pos a) (hcop.symm.dvd_of_dvd_mul_right hdvd_mul)
  nlinarith

/-- **Bilinear Small-Section Propagation**: if a `ℤ`-bilinear map `B` spans `Λ₃` on `Λ₁ × Λ₂`
and satisfies `‖B s₁ s₂‖ ≤ C * ‖s₁‖ * ‖s₂‖` (`0 < C`), then small-section generation at radii
`R₁ > 0` and `R₂ > 0` implies small-section generation of `Λ₃` at radius `C * R₁ * R₂`. -/
theorem isSmallSectionGeneratedAt_of_bilinear
    {E₁ E₂ E₃ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup E₃]
    {Λ₁ : Submodule ℤ E₁} {Λ₂ : Submodule ℤ E₂} {Λ₃ : Submodule ℤ E₃}
    (B : E₁ →ₗ[ℤ] E₂ →ₗ[ℤ] E₃)
    (hspan : Submodule.span ℤ {z : E₃ | ∃ x ∈ Λ₁, ∃ y ∈ Λ₂, B x y = z} = Λ₃)
    {C R₁ R₂ : ℝ} (hC : 0 < C) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hnorm : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hgen₁ : IsSmallSectionGeneratedAt Λ₁ R₁) (hgen₂ : IsSmallSectionGeneratedAt Λ₂ R₂) :
    IsSmallSectionGeneratedAt Λ₃ (C * R₁ * R₂) := by
  rw [isSmallSectionGeneratedAt_iff]
  refine le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1)
    (hspan.symm.le.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [← (isSmallSectionGeneratedAt_iff Λ₁ R₁).mp hgen₁] at hx
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
  · intro x₀ hx₀
    rw [← (isSmallSectionGeneratedAt_iff Λ₂ R₂).mp hgen₂] at hy
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hy
    · intro y₀ hy₀
      refine Submodule.subset_span ⟨hspan ▸ Submodule.subset_span ⟨x₀, hx₀.1, y₀, hy₀.1, rfl⟩, ?_⟩
      refine (hnorm x₀ y₀).trans_lt ?_
      rcases eq_or_lt_of_le (norm_nonneg y₀) with hy_zero | hy_pos
      · rw [← hy_zero, mul_zero]
        positivity
      · exact mul_lt_mul (mul_lt_mul_of_pos_left hx₀.2 hC) hy₀.2.le hy_pos (mul_pos hC hR₁).le
    · intro u₁ u₂ _ _ hu₁ hu₂
      simpa [map_add] using Submodule.add_mem _ hu₁ hu₂
    · intro n u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ n hu
  · intro u₁ u₂ _ _ hu₁ hu₂
    simpa [map_add, LinearMap.add_apply] using Submodule.add_mem _ hu₁ hu₂
  · intro n u _ hu
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ n hu

/-- **Coprime-Exponents Semigroup Upgrade**: in a graded multiplicative family of section lattices
with submultiplicative norms, small-section generation at `0` and at two coprime twists `p, q ≥ 1`
upgrades to small-section generation for **every** twist `m ≥ (p - 1) * (q - 1)`. -/
theorem isEventuallySmallGenerated_of_coprime_small
    {E : ℕ → Type*} [∀ m, SeminormedAddCommGroup (E m)]
    (Λ : ∀ m, Submodule ℤ (E m))
    (mulSec : ∀ m₁ m₂, E m₁ →ₗ[ℤ] E m₂ →ₗ[ℤ] E (m₁ + m₂))
    (hspan : ∀ m₁ m₂, Submodule.span ℤ
      {z : E (m₁ + m₂) | ∃ x ∈ Λ m₁, ∃ y ∈ Λ m₂, mulSec m₁ m₂ x y = z} = Λ (m₁ + m₂))
    (hnorm : ∀ m₁ m₂ x y, ‖mulSec m₁ m₂ x y‖ ≤ ‖x‖ * ‖y‖)
    (h0 : IsSmallSectionGeneratedAt (Λ 0) 1)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hp_gen : IsSmallSectionGeneratedAt (Λ p) 1) (hq_gen : IsSmallSectionGeneratedAt (Λ q) 1) :
    (∀ m ≥ (p - 1) * (q - 1), IsSmallSectionGeneratedAt (Λ m) 1) ∧
      IsEventuallySmallGenerated Λ := by
  have hstep : ∀ m₁ m₂, IsSmallSectionGeneratedAt (Λ m₁) 1 →
      IsSmallSectionGeneratedAt (Λ m₂) 1 → IsSmallSectionGeneratedAt (Λ (m₁ + m₂)) 1 :=
    fun m₁ m₂ h₁ h₂ ↦ by
      simpa using isSmallSectionGeneratedAt_of_bilinear (mulSec m₁ m₂) (hspan m₁ m₂)
        zero_lt_one zero_lt_one zero_lt_one (fun x y ↦ by simpa using hnorm m₁ m₂ x y) h₁ h₂
  have hmul : ∀ {r : ℕ}, IsSmallSectionGeneratedAt (Λ r) 1 →
      ∀ a : ℕ, IsSmallSectionGeneratedAt (Λ (a * r)) 1 := fun {r} hr a ↦ by
    induction a with
    | zero => exact (Nat.zero_mul r).symm ▸ h0
    | succ a ih => exact Nat.succ_mul a r ▸ hstep (a * r) r ih hr
  have hall : ∀ m ≥ (p - 1) * (q - 1), IsSmallSectionGeneratedAt (Λ m) 1 := fun m hm ↦ by
    obtain ⟨a, b, rfl⟩ := exists_add_mul_of_coprime hp hq hcop hm
    exact hstep (a * p) (b * q) (hmul hp_gen a) (hmul hq_gen b)
  exact ⟨hall, eventually_atTop.mpr ⟨(p - 1) * (q - 1), hall⟩⟩

/-- **Tensor-Product Permanence of Arithmetic Ampleness** (Zhang 1995, Cor. 4.8): if `Λ₁` and `Λ₂`
are eventually small-section generated and `B m` spans `Λ₃ m` on `Λ₁ m × Λ₂ m` with
`‖B m x y‖ ≤ ‖x‖ * ‖y‖` eventually, then `Λ₃` is eventually small-section generated. -/
theorem isEventuallySmallGenerated_of_tensor
    {E₁ E₂ E₃ : ℕ → Type*}
    [∀ m, SeminormedAddCommGroup (E₁ m)] [∀ m, SeminormedAddCommGroup (E₂ m)]
    [∀ m, SeminormedAddCommGroup (E₃ m)]
    {Λ₁ : ∀ m, Submodule ℤ (E₁ m)} {Λ₂ : ∀ m, Submodule ℤ (E₂ m)}
    {Λ₃ : ∀ m, Submodule ℤ (E₃ m)}
    (B : ∀ m, E₁ m →ₗ[ℤ] E₂ m →ₗ[ℤ] E₃ m)
    (hspan : ∀ᶠ m in atTop,
      Submodule.span ℤ {z : E₃ m | ∃ x ∈ Λ₁ m, ∃ y ∈ Λ₂ m, B m x y = z} = Λ₃ m)
    (hnorm : ∀ᶠ m in atTop, ∀ x y, ‖B m x y‖ ≤ ‖x‖ * ‖y‖)
    (h₁ : IsEventuallySmallGenerated Λ₁) (h₂ : IsEventuallySmallGenerated Λ₂) :
    IsEventuallySmallGenerated Λ₃ := by
  rw [isEventuallySmallGenerated_iff] at h₁ h₂ ⊢
  filter_upwards [hspan, hnorm, h₁, h₂] with m hsp hnm hg₁ hg₂
  simpa using isSmallSectionGeneratedAt_of_bilinear (B m) hsp zero_lt_one zero_lt_one zero_lt_one
    (fun x y ↦ by simpa using hnm x y) hg₁ hg₂

end SemigroupAndTensorPermanence

/-! ### Part 3: S. Zhang's Arithmetic Nakai–Moishezon Theorem -/

section ZhangArithmeticNakaiMoishezon

/-- **Arithmetic Bézout Divisor Height Condition** (forward direction of Zhang Thm. 4.2): for every
horizontal integral subscheme `Y` and eventually all `m`, global sections on `topSub` do not vanish
identically along `resMap Y m`, and every non-vanishing restriction satisfies
`degC Y * (-log ‖resMap Y m s‖) + ∑ Z ∈ comps, mult Z * heightArith Z ≤ m * heightArith Y` for
lower-dimensional horizontal divisor components `Z` (`subDim Z < subDim Y`, `0 ≤ mult Z`). -/
def IsHorizontalDivisorBezout {Sub : Type*}
    (topSub : Sub) (subDim : Sub → ℕ) (degC heightArith : Sub → ℝ)
    {E : Sub → ℕ → Type*} [∀ Y m, SeminormedAddCommGroup (E Y m)]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) (resMap : ∀ Y m, E topSub m →ₗ[ℤ] E Y m) : Prop :=
  ∀ Y : Sub, ∀ᶠ m : ℕ in atTop,
    (∃ s₀ ∈ Λ topSub m, resMap Y m s₀ ≠ 0) ∧
    ∀ s ∈ Λ topSub m, resMap Y m s ≠ 0 →
      ∃ (comps : Finset Sub) (mult : Sub → ℝ),
        (∀ Z ∈ comps, subDim Z < subDim Y ∧ 0 ≤ mult Z) ∧
        degC Y * (-log ‖resMap Y m s‖) + ∑ Z ∈ comps, mult Z * heightArith Z ≤
          (m : ℝ) * heightArith Y

/-- Unfolding characterization of `IsHorizontalDivisorBezout`. -/
@[scoped simp]
theorem isHorizontalDivisorBezout_iff {Sub : Type*}
    (topSub : Sub) (subDim : Sub → ℕ) (degC heightArith : Sub → ℝ)
    {E : Sub → ℕ → Type*} [∀ Y m, SeminormedAddCommGroup (E Y m)]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) (resMap : ∀ Y m, E topSub m →ₗ[ℤ] E Y m) :
    IsHorizontalDivisorBezout topSub subDim degC heightArith Λ resMap ↔
      ∀ Y : Sub, ∀ᶠ m : ℕ in atTop,
        (∃ s₀ ∈ Λ topSub m, resMap Y m s₀ ≠ 0) ∧
        ∀ s ∈ Λ topSub m, resMap Y m s ≠ 0 →
          ∃ (comps : Finset Sub) (mult : Sub → ℝ),
            (∀ Z ∈ comps, subDim Z < subDim Y ∧ 0 ≤ mult Z) ∧
            degC Y * (-log ‖resMap Y m s‖) + ∑ Z ∈ comps, mult Z * heightArith Z ≤
              (m : ℝ) * heightArith Y := Iff.rfl

/-- **Forward Direction of Zhang's Criterion**: eventual small-section generation of `Λ topSub`
implies `0 < heightArith Y` on every `Y : Sub`. -/
theorem heightArith_pos_of_isEventuallySmallGenerated
    {Sub : Type*} (topSub : Sub) (subDim : Sub → ℕ) (degC heightArith : Sub → ℝ)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) (resMap : ∀ Y m, E topSub m →ₗ[ℤ] E Y m)
    (hdeg_pos : ∀ Y : Sub, 0 < degC Y) (hres_norm : ∀ Y m, ∀ s ∈ Λ topSub m, ‖resMap Y m s‖ ≤ ‖s‖)
    (hbezout : IsHorizontalDivisorBezout topSub subDim degC heightArith Λ resMap)
    (hsmall : IsEventuallySmallGenerated (Λ topSub)) : ∀ Y : Sub, 0 < heightArith Y := by
  have hind : ∀ (n : ℕ) (Y : Sub), subDim Y = n → 0 < heightArith Y := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hYn
      obtain ⟨m, ⟨⟨hnonvan, hdiv⟩, hgen⟩, hm1⟩ :=
        (((hbezout Y).and hsmall).and (eventually_ge_atTop 1)).exists
      obtain ⟨s, hs_mem, hs_lt, hs_ne⟩ :=
        exists_mem_smallSectionSet_map_ne_zero hgen (resMap Y m) hnonvan
      obtain ⟨comps, mult, hcomps, hineq⟩ := hdiv s hs_mem hs_ne
      have ht_pos : 0 < ‖resMap Y m s‖ := norm_pos_iff.mpr hs_ne
      have hlog_pos : 0 < degC Y * (-log ‖resMap Y m s‖) :=
        mul_pos (hdeg_pos Y)
          (neg_pos.mpr (log_neg ht_pos ((hres_norm Y m s hs_mem).trans_lt hs_lt)))
      have hsum_nn : 0 ≤ ∑ Z ∈ comps, mult Z * heightArith Z := Finset.sum_nonneg fun Z hZ ↦
        mul_nonneg (hcomps Z hZ).2 (ih (subDim Z) (hYn ▸ (hcomps Z hZ).1) Z rfl).le
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      exact pos_of_mul_pos_right (by linarith) hm_pos.le
  exact fun Y ↦ hind (subDim Y) Y rfl

/-- **Cartier-Divisor Exact-Sequence Devisage and Polynomial-Norm Serre Lifting** (converse of
Zhang Thm. 4.2): every `Y : Sub` admits `C_mul > 0` and `deg_mul` so eventually any nonzero
`s₁ ∈ Λ Y p` induces `Λ`-preserving `mulS₁ m` and lower-dimensional divisor lifts `liftMap j m`
(`subDim (Z j) < subDim Y`, `shift j ≤ p`) of polynomial distortion jointly spanning `E Y m`. -/
def IsCartierDivisorDevisage {Sub : Type*} (subDim : Sub → ℕ)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)] [∀ Y m, NormedSpace ℝ (E Y m)]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) : Prop :=
  ∀ Y : Sub, ∃ (C_mul : ℝ) (deg_mul : ℕ), 0 < C_mul ∧
    ∀ᶠ p : ℕ in atTop, ∀ s₁ ∈ Λ Y p, s₁ ≠ 0 →
      ∃ (K : ℕ) (Z : Fin K → Sub) (shift : Fin K → ℕ) (M_lift : ℕ) (C_lift : ℝ) (deg_lift : ℕ)
        (mulS₁ : ∀ m, E Y (m - p) →ₗ[ℝ] E Y m)
        (liftMap : ∀ (j : Fin K) (m : ℕ), E (Z j) (m - shift j) →ₗ[ℝ] E Y m),
        0 < C_lift ∧ p ≤ M_lift ∧
        (∀ j, subDim (Z j) < subDim Y ∧ shift j ≤ p) ∧
        (∀ m, p ≤ m → (∀ u ∈ Λ Y (m - p), mulS₁ m u ∈ Λ Y m) ∧
          ∀ u, ‖mulS₁ m u‖ ≤ C_mul * ((p + 1 : ℕ) : ℝ) ^ deg_mul * ‖s₁‖ * ‖u‖) ∧
        (∀ j m, M_lift ≤ m → (∀ v ∈ Λ (Z j) (m - shift j), liftMap j m v ∈ Λ Y m) ∧
          ∀ v, ‖liftMap j m v‖ ≤ C_lift * ((m + 1 : ℕ) : ℝ) ^ deg_lift * ‖v‖) ∧
        (∀ m, M_lift ≤ m → ∀ w : E Y m, ∃ (u : E Y (m - p))
          (v : ∀ j : Fin K, E (Z j) (m - shift j)),
          w = mulS₁ m u + ∑ j : Fin K, liftMap j m (v j))

private def posFoldMin {K : ℕ} (a : ℝ) (f : Fin K → ℝ) : ℝ :=
  Fin.foldl K (fun acc j ↦ min acc (f j)) a

private lemma posFoldMin_props {K : ℕ} {a : ℝ} (ha : 0 < a) {f : Fin K → ℝ}
    (hf : ∀ j, 0 < f j) :
    0 < posFoldMin a f ∧ posFoldMin a f ≤ a ∧ ∀ j, posFoldMin a f ≤ f j := by
  unfold posFoldMin
  induction K with
  | zero => exact ⟨ha, le_rfl, fun j ↦ Fin.elim0 j⟩
  | succ K ih =>
    rw [Fin.foldl_succ_last]
    obtain ⟨hpos, hle_a, hle_f⟩ := ih (fun j ↦ hf j.castSucc)
    refine ⟨lt_min hpos (hf (Fin.last K)), (min_le_left _ _).trans hle_a, fun j ↦ ?_⟩
    exact j.lastCases (min_le_right _ _) fun i ↦ (min_le_left _ _).trans (hle_f i)

private lemma eventually_pow_mul_exp_neg_lt (C : ℝ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, C * ((m + 1 : ℕ) : ℝ) ^ k * exp (-η * (m : ℝ)) < 1 := by
  have htend_r : Tendsto (fun x : ℝ ↦ x ^ (k : ℝ) * exp (-(η / 2) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (η / 2) (half_pos hη)
  have htend_n : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * exp (-(η / 2) * ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) :=
    (htend_r.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr'
      (Eventually.of_forall fun m ↦ by
        dsimp only [Function.comp_apply]
        rw [← Nat.cast_add_one, Real.rpow_natCast])
  have htend_C : Tendsto (fun m : ℕ ↦ (|C| + 1) * exp (η / 2) *
      (((m + 1 : ℕ) : ℝ) ^ k * exp (-(η / 2) * ((m + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using htend_n.const_mul ((|C| + 1) * exp (η / 2))
  filter_upwards [(tendsto_order.mp htend_C).2 1 zero_lt_one] with m hm
  have hexp_le : exp (-η * (m : ℝ)) ≤ exp (η / 2) * exp (-(η / 2) * ((m + 1 : ℕ) : ℝ)) := by
    rw [← exp_add, Nat.cast_add, Nat.cast_one]
    exact exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hle : C * ((m + 1 : ℕ) : ℝ) ^ k * exp (-η * (m : ℝ)) ≤
      (|C| + 1) * ((m + 1 : ℕ) : ℝ) ^ k * (exp (η / 2) * exp (-(η / 2) * ((m + 1 : ℕ) : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity))
      hexp_le (exp_pos _).le (by positivity)
  exact hle.trans_lt (by linarith)

/-- **Converse Exponential Small-Section Spanning** (Zhang 1995, Proof of Theorem 4.2): if every
horizontal integral subscheme `Y : Sub` satisfies `0 < heightArith Y`, Gillet–Soulé Hilbert–Samuel
asymptotics, and Cartier-divisor devisage, then every `Y : Sub` admits `η > 0` such that `Λ Y m` is
generated over `ℤ` by sections of norm `< exp (-η * m)` for all sufficiently large `m`. -/
theorem exists_exp_small_generated_of_forall_heightArith_pos
    {Sub : Type*} (subDim : Sub → ℕ) (degC heightArith : Sub → ℝ)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)]
    [∀ Y m, NormedSpace ℝ (E Y m)] [∀ Y m, FiniteDimensional ℝ (E Y m)]
    [∀ Y m, MeasurableSpace (E Y m)] [∀ Y m, BorelSpace (E Y m)]
    (μ : ∀ Y m, Measure (E Y m)) [∀ Y m, (μ Y m).IsAddHaarMeasure]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) [∀ Y m, DiscreteTopology (Λ Y m)]
    [∀ Y m, IsZLattice ℝ (Λ Y m)]
    (hdim_pos : ∀ Y : Sub, 1 ≤ subDim Y) (hdeg_pos : ∀ Y : Sub, 0 < degC Y)
    (hrk_lim : ∀ Y : Sub, Tendsto
      (fun m : ℕ ↦ ((subDim Y - 1).factorial : ℝ) * (latticeRank (E Y m) : ℝ) /
        (m : ℝ) ^ (subDim Y - 1)) atTop (𝓝 (degC Y)))
    (hGS : ∀ Y : Sub, IsArithmeticHilbertSamuel (subDim Y - 1) (heightArith Y)
      (fun m ↦ minkowskiEulerChar (Λ Y m) (μ Y m)))
    (hdevisage : IsCartierDivisorDevisage subDim Λ)
    (hpos_height : ∀ Y : Sub, 0 < heightArith Y) :
    ∀ Y : Sub, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ m : ℕ in atTop, IsSmallSectionGeneratedAt (Λ Y m) (exp (-η * (m : ℝ))) := by
  have hind : ∀ (n : ℕ) (Y : Sub), subDim Y = n → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ m : ℕ in atTop, IsSmallSectionGeneratedAt (Λ Y m) (exp (-η * (m : ℝ))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hYn
      have hd1_eq : ((subDim Y - 1 + 1 : ℕ) : ℝ) = (subDim Y : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (hdim_pos Y)
      have hden_pos : 0 < ((subDim Y - 1 + 1 : ℕ) : ℝ) * degC Y :=
        hd1_eq ▸ mul_pos (Nat.cast_pos.mpr (hdim_pos Y)) (hdeg_pos Y)
      let ε₀ : ℝ := heightArith Y / (2 * (((subDim Y - 1 + 1 : ℕ) : ℝ) * degC Y))
      have hε₀_pos : 0 < ε₀ := div_pos (hpos_height Y) (mul_pos zero_lt_two hden_pos)
      have hε₀_lt : ε₀ < heightArith Y / (((subDim Y - 1 + 1 : ℕ) : ℝ) * degC Y) := by
        dsimp only [ε₀]
        rw [mul_comm (2 : ℝ), ← div_div]
        exact half_lt_self (div_pos (hpos_height Y) hden_pos)
      obtain ⟨C_mul, deg_mul, hC_mul_pos, hev_dev⟩ := hdevisage Y
      have hev_mink := eventually_exists_exp_small_section_of_arithVol_pos
        (hdeg_pos Y) hε₀_lt (μ Y) (Λ Y) (hrk_lim Y) (hGS Y)
      let ε₁ : ℝ := ε₀ / 2
      have hε₁_pos : 0 < ε₁ := half_pos hε₀_pos
      have hev_mul_small : ∀ᶠ p : ℕ in atTop,
          C_mul * ((p + 1 : ℕ) : ℝ) ^ deg_mul * exp (-ε₀ * (p : ℝ)) < exp (-ε₁ * (p : ℝ)) := by
        filter_upwards [eventually_pow_mul_exp_neg_lt C_mul deg_mul hε₁_pos] with p hp
        have hexp_split : exp (-ε₀ * (p : ℝ)) = exp (-ε₁ * (p : ℝ)) * exp (-ε₁ * (p : ℝ)) := by
          rw [← exp_add]
          congr 1
          dsimp only [ε₁]
          ring
        rw [hexp_split, ← mul_assoc]
        simpa using mul_lt_mul_of_pos_right hp (exp_pos (-ε₁ * (p : ℝ)))
      obtain ⟨p, ⟨⟨⟨s₁, hs₁_mem, hs₁_ne, hs₁_norm⟩, hdev_p⟩, hmul_lt_p⟩, hp1⟩ :=
        (((hev_mink.and hev_dev).and hev_mul_small).and (eventually_ge_atTop 1)).exists
      obtain ⟨K, Z, shift, M_lift, C_lift, deg_lift, mulS₁, liftMap,
        _, hp_le_M, hZ_props, hmul_props, hlift_props, hspan_eq⟩ := hdev_p s₁ hs₁_mem hs₁_ne
      have hs₁_fac : C_mul * ((p + 1 : ℕ) : ℝ) ^ deg_mul * ‖s₁‖ ≤ exp (-ε₁ * (p : ℝ)) :=
        (mul_le_mul_of_nonneg_left hs₁_norm.le
          (mul_nonneg hC_mul_pos.le (pow_nonneg (Nat.cast_nonneg _) _))).trans hmul_lt_p.le
      choose ηZ hηZ_pos hηZ_ev using fun j : Fin K ↦
        ih (subDim (Z j)) (hYn ▸ (hZ_props j).1) (Z j) rfl
      let η₂ : ℝ := posFoldMin (ε₁ / 2) (fun j ↦ ηZ j / 3)
      obtain ⟨hη₂_pos, hη₂_le_ε, hη₂_le_Z⟩ :=
        posFoldMin_props (f := fun j ↦ ηZ j / 3) (half_pos hε₁_pos)
          (fun j ↦ div_pos (hηZ_pos j) (by norm_num : (0 : ℝ) < 3))
      have hev_all_Z : ∀ᶠ m : ℕ in atTop, ∀ j : Fin K,
          IsSmallSectionGeneratedAt (Λ (Z j) (m - shift j))
            (exp (-ηZ j * ((m - shift j : ℕ) : ℝ))) ∧
          C_lift * ((m + 1 : ℕ) : ℝ) ^ deg_lift *
            exp (-ηZ j * ((m - shift j : ℕ) : ℝ)) < exp (-2 * η₂ * (m : ℝ)) := by
        rw [eventually_all]
        intro j
        obtain ⟨Mj, hMj⟩ := eventually_atTop.mp (hηZ_ev j)
        have hgap : 0 < ηZ j - 2 * η₂ := by linarith [hη₂_le_Z j]
        filter_upwards [eventually_pow_mul_exp_neg_lt
          (C_lift * exp (ηZ j * (shift j : ℝ))) deg_lift hgap,
          eventually_ge_atTop (Mj + shift j)] with m hbd hm_ge
        refine ⟨hMj (m - shift j) (by omega), ?_⟩
        have hexp_eq :
            C_lift * ((m + 1 : ℕ) : ℝ) ^ deg_lift * exp (-ηZ j * ((m - shift j : ℕ) : ℝ)) =
              (C_lift * exp (ηZ j * (shift j : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ deg_lift *
                exp (-(ηZ j - 2 * η₂) * (m : ℝ))) * exp (-2 * η₂ * (m : ℝ)) := by
          have hexp_sp : exp (-ηZ j * ((m : ℝ) - (shift j : ℝ))) =
              exp (ηZ j * (shift j : ℝ)) * exp (-(ηZ j - 2 * η₂) * (m : ℝ)) *
                exp (-2 * η₂ * (m : ℝ)) := by
            rw [← exp_add, ← exp_add]
            exact congrArg exp (by ring)
          rw [Nat.cast_sub (by omega : shift j ≤ m), hexp_sp]
          ring
        rw [hexp_eq]
        simpa using mul_lt_mul_of_pos_right hbd (exp_pos (-2 * η₂ * (m : ℝ)))
      obtain ⟨M_step, hM_step⟩ := eventually_atTop.mp
        (hev_all_Z.and (eventually_ge_atTop M_lift))
      have hbase_fin : ∀ r : Fin p, ∃ Br : ℝ, 1 ≤ Br ∧
          Submodule.span ℝ (smallSectionSet (Λ Y (M_step + r.1)) Br) = ⊤ := fun r ↦ by
        let b₀ := (Module.Free.chooseBasis ℤ (Λ Y (M_step + r.1))).ofZLatticeBasis ℝ
          (Λ Y (M_step + r.1))
        have hsp_Z := (Module.Free.chooseBasis ℤ (Λ Y (M_step + r.1))).ofZLatticeBasis_span ℝ
          (Λ Y (M_step + r.1))
        refine ⟨1 + ∑ i, ‖b₀ i‖,
          by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (b₀ i)],
          eq_top_iff.mpr (b₀.span_eq ▸ Submodule.span_mono ?_)⟩
        rintro _ ⟨i, rfl⟩
        exact ⟨hsp_Z.le (Submodule.subset_span ⟨i, rfl⟩),
          by linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (b₀ j)) (Finset.mem_univ i)]⟩
      choose B_fn hB_fn_ge hB_fn_span using hbase_fin
      let B_max : ℝ := 1 + ∑ r : Fin p, B_fn r
      have hB_max_ge : 1 ≤ B_max := by
        dsimp only [B_max]
        linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ zero_le_one.trans (hB_fn_ge r)]
      let B₀ : ℝ := B_max * exp (2 * η₂ * ((M_step + p : ℕ) : ℝ))
      have hB₀_ge : 1 ≤ B₀ :=
        one_le_mul_of_one_le_of_one_le hB_max_ge (one_le_exp (by positivity))
      have hprog : ∀ (q : ℕ) (r : Fin p),
          Submodule.span ℝ (smallSectionSet (Λ Y (M_step + r.1 + q * p))
            (B₀ * exp (-2 * η₂ * ((M_step + r.1 + q * p : ℕ) : ℝ)))) = ⊤ := by
        intro q
        induction q with
        | zero =>
          intro r
          rw [Nat.zero_mul, Nat.add_zero, eq_top_iff, ← hB_fn_span r]
          refine Submodule.span_mono (smallSectionSet_mono _ ?_)
          have hr_le : B_fn r ≤ B_max := by
            dsimp only [B_max]
            linarith [Finset.single_le_sum
              (fun s _ ↦ zero_le_one.trans (hB_fn_ge s)) (Finset.mem_univ r)]
          have hexp_ge : 1 ≤ exp (2 * η₂ * ((M_step + p : ℕ) : ℝ)) *
              exp (-2 * η₂ * ((M_step + r.1 : ℕ) : ℝ)) := by
            rw [← exp_add]
            refine one_le_exp ?_
            have hr_lt : (r.1 : ℝ) < (p : ℝ) := by exact_mod_cast r.2
            push_cast
            nlinarith
          have hmul_le := mul_le_mul_of_nonneg_left hexp_ge (zero_le_one.trans hB_max_ge)
          dsimp only [B₀]
          linarith
        | succ q ihq =>
          intro r
          let m' : ℕ := M_step + r.1 + q * p
          let m : ℕ := M_step + r.1 + (q + 1) * p
          have hm_eq : m = m' + p := by simp only [m, m', add_mul, one_mul, add_assoc]
          have hm_sub : m - p = m' := by omega
          obtain ⟨hZ_m, hm_ge_lift⟩ := hM_step m (by omega)
          have hm_ge_p : p ≤ m := hp_le_M.trans hm_ge_lift
          rw [eq_top_iff]
          intro w _
          obtain ⟨u, v, rfl⟩ := hspan_eq m hm_ge_lift w
          refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ ↦ ?_)
          · have htop_mp : Submodule.span ℝ
                (smallSectionSet (Λ Y (m - p)) (B₀ * exp (-2 * η₂ * ((m - p : ℕ) : ℝ)))) = ⊤ :=
              hm_sub ▸ ihq r
            have hu_mem : u ∈ Submodule.span ℝ
                (smallSectionSet (Λ Y (m - p)) (B₀ * exp (-2 * η₂ * ((m - p : ℕ) : ℝ)))) :=
              htop_mp.symm ▸ Submodule.mem_top
            have hmap_u := Submodule.mem_map_of_mem hu_mem (f := mulS₁ m)
            rw [LinearMap.map_span] at hmap_u
            refine (Submodule.span_mono ?_) hmap_u
            rintro _ ⟨g, ⟨hg_Λ, hg_norm⟩, rfl⟩
            refine ⟨(hmul_props m hm_ge_p).1 g hg_Λ, ?_⟩
            have hexp_p : exp (-ε₁ * (p : ℝ)) ≤ exp (-2 * η₂ * (p : ℝ)) :=
              exp_le_exp.mpr (by nlinarith)
            have hexp_mp : exp (-2 * η₂ * (p : ℝ)) *
                (B₀ * exp (-2 * η₂ * ((m - p : ℕ) : ℝ))) = B₀ * exp (-2 * η₂ * (m : ℝ)) := by
              have h1 : exp (-2 * η₂ * (m : ℝ)) =
                  exp (-2 * η₂ * (p : ℝ)) * exp (-2 * η₂ * ((m - p : ℕ) : ℝ)) := by
                rw [hm_sub, hm_eq, ← exp_add]
                push_cast
                exact congrArg exp (by ring)
              rw [h1]
              ring
            refine ((hmul_props m hm_ge_p).2 g).trans_lt
              ((mul_le_mul_of_nonneg_right hs₁_fac (norm_nonneg g)).trans_lt ?_)
            rw [← hexp_mp]
            rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
            · rw [← hg0, mul_zero]
              positivity
            · exact mul_lt_mul' hexp_p hg_norm hg_pos.le (exp_pos _)
          · obtain ⟨hgen_Z, hbd_Z⟩ := hZ_m j
            have hv_mem : v j ∈ Submodule.span ℝ (smallSectionSet (Λ (Z j) (m - shift j))
                (exp (-ηZ j * ((m - shift j : ℕ) : ℝ)))) := by
              let bL := (Module.Free.chooseBasis ℤ (Λ (Z j) (m - shift j))).ofZLatticeBasis ℝ
                (Λ (Z j) (m - shift j))
              have hspL := (Module.Free.chooseBasis ℤ (Λ (Z j) (m - shift j))).ofZLatticeBasis_span
                ℝ (Λ (Z j) (m - shift j))
              rw [← Submodule.span_span_of_tower ℤ, (isSmallSectionGeneratedAt_iff _ _).mp hgen_Z,
                ← hspL, Submodule.span_span_of_tower ℤ, bL.span_eq]
              exact Submodule.mem_top
            have hmap_v := Submodule.mem_map_of_mem hv_mem (f := liftMap j m)
            rw [LinearMap.map_span] at hmap_v
            refine (Submodule.span_mono ?_) hmap_v
            rintro _ ⟨h, ⟨hh_Λ, hh_norm⟩, rfl⟩
            refine ⟨(hlift_props j m hm_ge_lift).1 h hh_Λ, ?_⟩
            calc
              ‖liftMap j m h‖ ≤ C_lift * ((m + 1 : ℕ) : ℝ) ^ deg_lift * ‖h‖ :=
                (hlift_props j m hm_ge_lift).2 h
              _ ≤ C_lift * ((m + 1 : ℕ) : ℝ) ^ deg_lift *
                  exp (-ηZ j * ((m - shift j : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hh_norm.le (by positivity)
              _ < exp (-2 * η₂ * (m : ℝ)) := hbd_Z
              _ ≤ B₀ * exp (-2 * η₂ * (m : ℝ)) := by
                simpa using mul_le_mul_of_nonneg_right hB₀_ge (exp_pos _).le
      have hall_span : ∀ m ≥ M_step,
          Submodule.span ℝ (smallSectionSet (Λ Y m) (B₀ * exp (-2 * η₂ * (m : ℝ)))) = ⊤ :=
        fun m hm ↦ by
          let rem : Fin p := ⟨(m - M_step) % p, Nat.mod_lt _ hp1⟩
          let quot : ℕ := (m - M_step) / p
          have hdiv : rem.1 + quot * p = m - M_step :=
            mul_comm quot p ▸ Nat.mod_add_div (m - M_step) p
          exact (by omega : m = M_step + rem.1 + quot * p) ▸ hprog quot rem
      have hev_rk_bd : ∀ᶠ m : ℕ in atTop,
          (latticeRank (E Y m) : ℝ) ≤ (2 * degC Y) * ((m + 1 : ℕ) : ℝ) ^ (subDim Y - 1) := by
        filter_upwards [(tendsto_order.mp (hrk_lim Y)).2 (2 * degC Y) (by linarith [hdeg_pos Y]),
          eventually_ge_atTop 1] with m hm hm1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hfac_ge : (1 : ℝ) ≤ ((subDim Y - 1).factorial : ℝ) :=
          by exact_mod_cast Nat.succ_le_of_lt (subDim Y - 1).factorial_pos
        have h1 : ((subDim Y - 1).factorial : ℝ) * (latticeRank (E Y m) : ℝ) <
            (2 * degC Y) * (m : ℝ) ^ (subDim Y - 1) := (div_lt_iff₀ (pow_pos hm_pos _)).mp hm
        have h2 : (latticeRank (E Y m) : ℝ) ≤
            ((subDim Y - 1).factorial : ℝ) * (latticeRank (E Y m) : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right hfac_ge (Nat.cast_nonneg _)
        have h3 : (m : ℝ) ^ (subDim Y - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (subDim Y - 1) := by
          push_cast
          exact pow_le_pow_left₀ hm_pos.le (by linarith) _
        exact (by linarith : (latticeRank (E Y m) : ℝ) ≤ (2 * degC Y) * (m : ℝ) ^ (subDim Y - 1)
          ).trans (mul_le_mul_of_nonneg_left h3 (by linarith [hdeg_pos Y]))
      refine ⟨η₂, hη₂_pos, ?_⟩
      filter_upwards [hev_rk_bd, eventually_pow_mul_exp_neg_lt
        ((1 + 2 * degC Y) * B₀) (subDim Y - 1) hη₂_pos,
        eventually_ge_atTop M_step] with m hrk_bd hrd hm_step
      let δ : ℝ := B₀ * exp (-2 * η₂ * (m : ℝ))
      have hδ_pos : 0 < δ := mul_pos (zero_lt_one.trans_le hB₀_ge) (exp_pos _)
      have hone_le_pow : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (subDim Y - 1) :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_pos m)
      have hmax_le : max (1 : ℝ) (latticeRank (E Y m) : ℝ) ≤
          (1 + 2 * degC Y) * ((m + 1 : ℕ) : ℝ) ^ (subDim Y - 1) :=
        max_le (by nlinarith [hdeg_pos Y]) (by linarith [hrk_bd, hone_le_pow])
      have hexp_eq : ((1 + 2 * degC Y) * B₀ * ((m + 1 : ℕ) : ℝ) ^ (subDim Y - 1) *
          exp (-η₂ * (m : ℝ))) * exp (-η₂ * (m : ℝ)) =
            (1 + 2 * degC Y) * ((m + 1 : ℕ) : ℝ) ^ (subDim Y - 1) * δ := by
        have hδ_sp : exp (-2 * η₂ * (m : ℝ)) = exp (-η₂ * (m : ℝ)) * exp (-η₂ * (m : ℝ)) := by
          rw [← exp_add]
          exact congrArg exp (by ring)
        dsimp only [δ]
        rw [hδ_sp]
        ring
      have hprod_lt : max (1 : ℝ) (latticeRank (E Y m) : ℝ) * δ < exp (-η₂ * (m : ℝ)) :=
        (mul_le_mul_of_nonneg_right hmax_le hδ_pos.le).trans_lt
          (hexp_eq ▸ by simpa using mul_lt_mul_of_pos_right hrd (exp_pos (-η₂ * (m : ℝ))))
      exact isSmallSectionGeneratedAt_mono hprod_lt.le
        (isSmallSectionGeneratedAt_of_span_real_eq_top (Λ Y m) hδ_pos (hall_span m hm_step))
  exact fun Y ↦ hind (subDim Y) Y rfl

/-- **Converse Direction of Zhang's Arithmetic Nakai–Moishezon Criterion**: strict positivity of
`heightArith Y` on every `Y : Sub` implies eventual small-section generation of `Λ topSub`. -/
theorem isEventuallySmallGenerated_of_forall_heightArith_pos
    {Sub : Type*} (topSub : Sub) (subDim : Sub → ℕ) (degC heightArith : Sub → ℝ)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)]
    [∀ Y m, NormedSpace ℝ (E Y m)] [∀ Y m, FiniteDimensional ℝ (E Y m)]
    [∀ Y m, MeasurableSpace (E Y m)] [∀ Y m, BorelSpace (E Y m)]
    (μ : ∀ Y m, Measure (E Y m)) [∀ Y m, (μ Y m).IsAddHaarMeasure]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) [∀ Y m, DiscreteTopology (Λ Y m)]
    [∀ Y m, IsZLattice ℝ (Λ Y m)] (hdim_pos : ∀ Y : Sub, 1 ≤ subDim Y)
    (hdeg_pos : ∀ Y : Sub, 0 < degC Y)
    (hrk_lim : ∀ Y : Sub, Tendsto
      (fun m : ℕ ↦ ((subDim Y - 1).factorial : ℝ) * (latticeRank (E Y m) : ℝ) /
        (m : ℝ) ^ (subDim Y - 1)) atTop (𝓝 (degC Y)))
    (hGS : ∀ Y : Sub, IsArithmeticHilbertSamuel (subDim Y - 1) (heightArith Y)
      (fun m ↦ minkowskiEulerChar (Λ Y m) (μ Y m)))
    (hdevisage : IsCartierDivisorDevisage subDim Λ)
    (hpos_height : ∀ Y : Sub, 0 < heightArith Y) :
    IsEventuallySmallGenerated (Λ topSub) := by
  obtain ⟨η, hη_pos, hev⟩ := exists_exp_small_generated_of_forall_heightArith_pos
    subDim degC heightArith μ Λ hdim_pos hdeg_pos hrk_lim hGS hdevisage hpos_height topSub
  rw [isEventuallySmallGenerated_iff]
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  exact isSmallSectionGeneratedAt_mono (exp_le_one_iff.mpr (by nlinarith)) hm

/-- **Zhang's Arithmetic Nakai–Moishezon Theorem** (Zhang 1995, Theorem 4.2): every `Y : Sub` has
`0 < heightArith Y` iff `Λ topSub` is eventually generated over `ℤ` by sections of norm `< 1`. -/
theorem zhang_arithmetic_nakai_moishezon_iff
    {Sub : Type*} (topSub : Sub) (subDim : Sub → ℕ) (degC heightArith : Sub → ℝ)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)]
    [∀ Y m, NormedSpace ℝ (E Y m)] [∀ Y m, FiniteDimensional ℝ (E Y m)]
    [∀ Y m, MeasurableSpace (E Y m)] [∀ Y m, BorelSpace (E Y m)]
    (μ : ∀ Y m, Measure (E Y m)) [∀ Y m, (μ Y m).IsAddHaarMeasure]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) [∀ Y m, DiscreteTopology (Λ Y m)]
    [∀ Y m, IsZLattice ℝ (Λ Y m)] (resMap : ∀ Y m, E topSub m →ₗ[ℤ] E Y m)
    (hdim_pos : ∀ Y : Sub, 1 ≤ subDim Y) (hdeg_pos : ∀ Y : Sub, 0 < degC Y)
    (hres_norm : ∀ Y m, ∀ s ∈ Λ topSub m, ‖resMap Y m s‖ ≤ ‖s‖)
    (hbezout : IsHorizontalDivisorBezout topSub subDim degC heightArith Λ resMap)
    (hrk_lim : ∀ Y : Sub, Tendsto
      (fun m : ℕ ↦ ((subDim Y - 1).factorial : ℝ) * (latticeRank (E Y m) : ℝ) /
        (m : ℝ) ^ (subDim Y - 1)) atTop (𝓝 (degC Y)))
    (hGS : ∀ Y : Sub, IsArithmeticHilbertSamuel (subDim Y - 1) (heightArith Y)
      (fun m ↦ minkowskiEulerChar (Λ Y m) (μ Y m)))
    (hdevisage : IsCartierDivisorDevisage subDim Λ) :
    (∀ Y : Sub, 0 < heightArith Y) ↔ IsEventuallySmallGenerated (Λ topSub) :=
  ⟨isEventuallySmallGenerated_of_forall_heightArith_pos topSub subDim degC heightArith μ Λ
      hdim_pos hdeg_pos hrk_lim hGS hdevisage,
    heightArith_pos_of_isEventuallySmallGenerated topSub subDim degC heightArith Λ resMap
      hdeg_pos hres_norm hbezout⟩

end ZhangArithmeticNakaiMoishezon

/-! ### Part 4: Projective Realizations (`d ≥ 1`, `[NumberField F]`) and Sharpness Counterexample -/

section ProjectiveNakaiAndSharpness

/-- Over any number field `F` and relative dimension `d : ℕ`, strictly positive coordinate weights
`∀ j, 0 < w j` imply eventual small-section generation of `projectiveSectionLattice F d w`. -/
theorem isEventuallySmallGenerated_projectiveSectionLattice_of_pos
    (F : Type*) [Field F] [NumberField F] (d : ℕ) (w : Fin (d + 1) → ℝ)
    (hw : ∀ j : Fin (d + 1), 0 < w j) :
    IsEventuallySmallGenerated (projectiveSectionLattice F d w) := by
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hw j
  let B_F : ℝ := 1 + ∑ i : Fin (numberFieldRank F), ‖integerCoordBasis F i‖
  rw [isEventuallySmallGenerated_iff]
  filter_upwards [eventually_pow_mul_exp_neg_lt B_F 0 hw_min_pos] with m hm
  simp only [pow_zero, mul_one] at hm
  rw [isSmallSectionGeneratedAt_iff]
  refine le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1) (Submodule.span_mono ?_)
  rintro _ ⟨⟨i, α⟩, rfl⟩
  refine ⟨Submodule.subset_span ⟨(i, α), rfl⟩, ?_⟩
  have hα_real : (∑ j : Fin (d + 1), (α.1 j : ℝ)) = (m : ℝ) := by
    exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp α.2
  have hw_ge : (m : ℝ) * w_min ≤ monomialWeight w α := by
    rw [monomialWeight_def, ← hα_real, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ j)) (Nat.cast_nonneg _)
  have hbi_le : ‖integerCoordBasis F i‖ ≤ B_F := by
    dsimp only [B_F]
    linarith [Finset.single_le_sum
      (fun k _ ↦ norm_nonneg (integerCoordBasis F k)) (Finset.mem_univ i)]
  have hnorm_le : ‖projectiveSectionBasis F d w m (i, α)‖ ≤
      exp (-monomialWeight w α) * ‖integerCoordBasis F i‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨k, β⟩ ↦ ?_
    rw [projectiveSectionBasis_apply]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (integerCoordBasis F i) k) (exp_pos _).le
    · rw [norm_zero]
      positivity
  exact (hnorm_le.trans (mul_le_mul (exp_le_exp.mpr (by linarith)) hbi_le
    (norm_nonneg _) (exp_pos (-w_min * (m : ℝ))).le)).trans_lt (mul_comm _ B_F ▸ hm)

/-- Pure coordinate monomial $X_j^m \in \mathcal{M}_{d, m}$ concentrated on coordinate `j`. -/
def pureCoordMonomial (d : ℕ) (j : Fin (d + 1)) (m : ℕ) : MonomialIdx d m :=
  ⟨Pi.single j m, by simp [Finset.Nat.mem_antidiagonalTuple]⟩

/-- The toric weight of `pureCoordMonomial d j m` equals `m * w j`. -/
@[scoped simp]
theorem monomialWeight_pureCoordMonomial (d : ℕ) (w : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (m : ℕ) :
    monomialWeight w (pureCoordMonomial d j m) = (m : ℝ) * w j := by
  simp [monomialWeight_def, pureCoordMonomial, Pi.single_apply]

private lemma ratSection_coord_int_repr {r m : ℕ} {w : Fin (r + 1) → ℝ}
    {s : Fin (numberFieldRank ℚ) × MonomialIdx r m → ℝ}
    (hs : s ∈ projectiveSectionLattice ℚ r w m)
    (k : Fin (numberFieldRank ℚ)) (α : MonomialIdx r m) :
    ∃ z : ℤ, s (k, α) =
      (z : ℝ) * (exp (-monomialWeight w α) * integerCoordBasis ℚ k k) ∧
      |s (k, α)| = |(z : ℝ)| * exp (-monomialWeight w α) := by
  obtain ⟨z, hz⟩ :=
    (Basis.mem_span_iff_repr_mem ℤ (projectiveSectionBasis ℚ r w m) s).mp hs (k, α)
  have huniq : (Finset.univ : Finset (Fin (numberFieldRank ℚ))) = {k} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have hj : j.1 < 1 := j.2.trans_eq numberFieldRank_rat
    have hk : k.1 < 1 := k.2.trans_eq numberFieldRank_rat
    exact Fin.ext (by omega)
  have hs_eq : s (k, α) = (z : ℝ) * (exp (-monomialWeight w α) * integerCoordBasis ℚ k k) := by
    conv_lhs => rw [← (projectiveSectionBasis ℚ r w m).sum_repr s]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      projectiveSectionBasis_apply, mul_ite, mul_zero, huniq, Finset.sum_singleton,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← hz, eq_intCast]
  refine ⟨z, hs_eq, ?_⟩
  rw [hs_eq, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_integerCoordBasis_rat_apply, mul_one]

private lemma exp_neg_weight_le_abs_of_mem_rat {r m : ℕ} {w : Fin (r + 1) → ℝ}
    {s : Fin (numberFieldRank ℚ) × MonomialIdx r m → ℝ}
    (hs : s ∈ projectiveSectionLattice ℚ r w m)
    {k : Fin (numberFieldRank ℚ)} {α : MonomialIdx r m} (hne : s (k, α) ≠ 0) :
    exp (-monomialWeight w α) ≤ |s (k, α)| := by
  obtain ⟨z, hval, habs⟩ := ratSection_coord_int_repr hs k α
  have hz_ne : z ≠ 0 := fun h0 ↦ hne (by simp [hval, h0])
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
  simpa [habs] using mul_le_mul_of_nonneg_right hz1 (exp_pos (-monomialWeight w α)).le

/-- Over `ℚ`, positive coordinate weights give small-section generation at every twist `1 ≤ m`. -/
theorem isSmallSectionGeneratedAt_projectiveSectionLattice_rat_of_pos {d m : ℕ} (hm : 1 ≤ m)
    (w : Fin (d + 1) → ℝ) (hw : ∀ j : Fin (d + 1), 0 < w j) :
    IsSmallSectionGeneratedAt (projectiveSectionLattice ℚ d w m) 1 := by
  rw [isSmallSectionGeneratedAt_iff]
  refine le_antisymm (Submodule.span_le.mpr fun s hs ↦ hs.1) (Submodule.span_mono ?_)
  rintro _ ⟨⟨i, α⟩, rfl⟩
  refine ⟨Submodule.subset_span ⟨(i, α), rfl⟩, ?_⟩
  have hsum_pos : 0 < monomialWeight w α := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d + 1), 0 < α.1 j₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin (d + 1), α.1 j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
      have hm_eq := Finset.Nat.mem_antidiagonalTuple.mp α.2
      omega
    rw [monomialWeight_def]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (Nat.cast_pos.mpr hj₀) (hw j₀)⟩
  have hle : ‖projectiveSectionBasis ℚ d w m (i, α)‖ ≤ exp (-monomialWeight w α) := by
    refine (pi_norm_le_iff_of_nonneg (exp_pos (-monomialWeight w α)).le).mpr fun ⟨k, β⟩ ↦ ?_
    rw [projectiveSectionBasis_apply]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_integerCoordBasis_rat_apply,
        mul_one]
    · rw [norm_zero]
      positivity
  exact hle.trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hsum_pos))

/-- Necessary coordinate positivity at a single twist `1 ≤ m`: if
`projectiveSectionLattice ℚ d w m` is generated over `ℤ` by sections of norm `< 1`, then
`0 < w j` for every coordinate `j : Fin (d + 1)`. -/
theorem coord_weight_pos_of_isSmallSectionGeneratedAt_rat {d m : ℕ} (hm : 1 ≤ m)
    {w : Fin (d + 1) → ℝ}
    (hgen : IsSmallSectionGeneratedAt (projectiveSectionLattice ℚ d w m) 1)
    (j : Fin (d + 1)) : 0 < w j := by
  let k₀ : Fin (numberFieldRank ℚ) := ⟨0, by simp [numberFieldRank_rat]⟩
  let αj : MonomialIdx d m := pureCoordMonomial d j m
  let evalJ : (Fin (numberFieldRank ℚ) × MonomialIdx d m → ℝ) →ₗ[ℤ] ℝ :=
    { toFun := fun s ↦ s (k₀, αj), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hb_ne : integerCoordBasis ℚ k₀ k₀ ≠ 0 := fun h0 ↦ by
    simpa [h0] using abs_integerCoordBasis_rat_apply k₀ k₀
  have hnonvan : ∃ x ∈ projectiveSectionLattice ℚ d w m, evalJ x ≠ 0 :=
    ⟨projectiveSectionBasis ℚ d w m (k₀, αj), Submodule.subset_span ⟨(k₀, αj), rfl⟩, by
      simp only [evalJ, LinearMap.coe_mk, AddHom.coe_mk, projectiveSectionBasis_apply, ↓reduceIte]
      exact mul_ne_zero (exp_pos _).ne' hb_ne⟩
  obtain ⟨s, hs_mem, hs_lt, hs_ne⟩ := exists_mem_smallSectionSet_map_ne_zero hgen evalJ hnonvan
  have hle := exp_neg_weight_le_abs_of_mem_rat hs_mem hs_ne
  rw [monomialWeight_pureCoordMonomial, ← neg_mul] at hle
  have hneg : -(m : ℝ) * w j < 0 :=
    exp_lt_one_iff.mp (hle.trans_lt
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm s (k₀, αj)).trans_lt hs_lt))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- **Projective Nakai–Moishezon Equivalence on $\mathbb{P}^d_{\mathbb{Z}}$**: for any `d : ℕ` and
`w : Fin (d + 1) → ℝ`, `projectiveSectionLattice ℚ d w` is eventually small-section generated if
and only if every nonempty coordinate subscheme `I` has `0 < ∑ i ∈ I, w i`. -/
theorem isEventuallySmallGenerated_projectiveSectionLattice_rat_iff
    (d : ℕ) (w : Fin (d + 1) → ℝ) :
    IsEventuallySmallGenerated (projectiveSectionLattice ℚ d w) ↔
      ∀ I : Finset (Fin (d + 1)), I.Nonempty → 0 < ∑ i ∈ I, w i := by
  refine ⟨fun hsmall I hI ↦ ?_, fun hall ↦
    isEventuallySmallGenerated_projectiveSectionLattice_of_pos ℚ d w fun j ↦ by
      simpa using hall {j} (Finset.singleton_nonempty j)⟩
  obtain ⟨m, hm_gen, hm1⟩ := (hsmall.and (eventually_ge_atTop 1)).exists
  exact Finset.sum_pos
    (fun i _ ↦ coord_weight_pos_of_isSmallSectionGeneratedAt_rat hm1 hm_gen i) hI

private lemma pos_weights_three : ∀ j : Fin 3, (0 : ℝ) < (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ by
  fin_cases j
  · norm_num
  · norm_num
  · norm_num

private lemma pos_weights_four : ∀ j : Fin 4, (0 : ℝ) < (![1, 2, 1, 2] : Fin 4 → ℝ) j := fun j ↦ by
  fin_cases j
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Closed `0`-binder ground realization (`d = 2`): `projectiveThreefoldLattice` is arithmetically
ample (`IsEventuallySmallGenerated`). -/
theorem isEventuallySmallGenerated_projectiveThreefoldLattice :
    IsEventuallySmallGenerated projectiveThreefoldLattice :=
  isEventuallySmallGenerated_projectiveSectionLattice_of_pos ℚ 2 ![1, 1, 1] pos_weights_three

/-- Closed `0`-binder ground realization (`d = 3`): `projectiveFourfoldLattice` is arithmetically
ample (`IsEventuallySmallGenerated`). -/
theorem isEventuallySmallGenerated_projectiveFourfoldLattice :
    IsEventuallySmallGenerated projectiveFourfoldLattice :=
  isEventuallySmallGenerated_projectiveSectionLattice_of_pos ℚ 3 ![1, 2, 1, 2] pos_weights_four

/-- Closed `0`-binder `d = 2` **big-but-not-ample** threefold section lattice on
$\mathbb{P}^2_{\mathbb{Z}}$ with weights `![-1, 2, 2]`: top self-intersection is $3 > 0$, yet
horizontal coordinate curve $Y_{\{0\}}$ has height $-1 \le 0$. -/
noncomputable def bigUnampleThreefoldLattice (m : ℕ) :
    Submodule ℤ (Fin (numberFieldRank ℚ) × MonomialIdx 2 m → ℝ) :=
  projectiveSectionLattice ℚ 2 ![-1, 2, 2] m

/-- **Sharpness Counterexample (Arithmetically Big yet Not Arithmetically Ample)**:
`bigUnampleThreefoldLattice` has positive top self-intersection volume `3 > 0` and nonzero small
sections `‖s‖ < 1` eventually, yet fails `IsSmallSectionGeneratedAt ... 1` at every `1 ≤ m`. -/
theorem big_not_ample_bigUnampleThreefoldLattice :
    IsArithmeticHilbertSamuel 2 3
      (fun m ↦ covolumeEulerChar (bigUnampleThreefoldLattice m) volume) ∧
    (∀ᶠ m in atTop, ∃ s ∈ bigUnampleThreefoldLattice m, s ≠ 0 ∧ ‖s‖ < 1) ∧
    (∀ m : ℕ, 1 ≤ m → ¬ IsSmallSectionGeneratedAt (bigUnampleThreefoldLattice m) 1) ∧
    ¬ IsEventuallySmallGenerated bigUnampleThreefoldLattice := by
  have hgs : IsArithmeticHilbertSamuel 2 3
      (fun m ↦ covolumeEulerChar (bigUnampleThreefoldLattice m) volume) := by
    unfold bigUnampleThreefoldLattice
    have hbase := isArithmeticHilbertSamuel_projectiveSectionLattice ℚ 2 ![-1, 2, 2]
    have hsum : (numberFieldRank ℚ : ℝ) * (∑ j : Fin 3, (![-1, 2, 2] : Fin 3 → ℝ) j) = 3 := by
      rw [numberFieldRank_rat, Fin.sum_univ_three]
      norm_num
    rwa [hsum] at hbase
  have hex_small : ∀ᶠ m in atTop, ∃ s ∈ bigUnampleThreefoldLattice m, s ≠ 0 ∧ ‖s‖ < 1 := by
    filter_upwards [eventually_eulerChar_pos_of_arithVol_pos (by norm_num : (0 : ℝ) < 3) hgs]
      with m hm
    rw [← minkowskiEulerChar_pi_eq_covolumeEulerChar] at hm
    unfold bigUnampleThreefoldLattice at hm ⊢
    exact exists_ne_zero_norm_lt_one_of_minkowskiEulerChar_pos _ volume hm
  have hnot_at : ∀ m : ℕ, 1 ≤ m → ¬ IsSmallSectionGeneratedAt (bigUnampleThreefoldLattice m) 1 :=
    fun m hm hgen ↦ by
      have hw0 := coord_weight_pos_of_isSmallSectionGeneratedAt_rat hm hgen 0
      norm_num at hw0
  refine ⟨hgs, hex_small, hnot_at, fun hev ↦ ?_⟩
  obtain ⟨m, hm_gen, hm1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  exact hnot_at m hm1 hm_gen

/-- Closed `0`-binder ground witness (`d = 2`, twist `1`) for `IsSmallSectionGeneratedAt`. -/
theorem isSmallSectionGeneratedAt_projectiveThreefoldLattice_one :
    IsSmallSectionGeneratedAt (projectiveThreefoldLattice 1) 1 :=
  isSmallSectionGeneratedAt_projectiveSectionLattice_rat_of_pos (le_refl 1) ![1, 1, 1]
    pos_weights_three

/-- Closed `0`-binder ground witness (`d = 3`, twist `1`) for `IsSmallSectionGeneratedAt`. -/
theorem isSmallSectionGeneratedAt_projectiveFourfoldLattice_one :
    IsSmallSectionGeneratedAt (projectiveFourfoldLattice 1) 1 :=
  isSmallSectionGeneratedAt_projectiveSectionLattice_rat_of_pos (le_refl 1) ![1, 2, 1, 2]
    pos_weights_four

private lemma monomialWeight_const (r m : ℕ) (c : ℝ) (α : MonomialIdx r m) :
    monomialWeight (fun _ : Fin (r + 1) ↦ c) α = (m : ℝ) * c := by
  rw [monomialWeight_def, ← Finset.sum_mul, ← Nat.cast_sum,
    Finset.Nat.mem_antidiagonalTuple.mp α.2]

/-- Horizontal coordinate flag section lattices $\Lambda_{\mathbb{P}^Y_{\mathbb{Z}}}(m)$ on
$\mathbb{P}^0_{\mathbb{Z}} \subset \dots \subset \mathbb{P}^d_{\mathbb{Z}}$ with weight `c`. -/
noncomputable abbrev projectiveFlagLattice (d : ℕ) (c : ℝ) (Y : Fin (d + 1)) (m : ℕ) :
    Submodule ℤ (Fin (numberFieldRank ℚ) × MonomialIdx Y.1 m → ℝ) :=
  projectiveSectionLattice ℚ Y.1 (fun _ ↦ c) m

/-- Zero-extension of a degree-`m` monomial on $\mathbb{P}^Y$ (`Y : Fin (d + 1)`) to
$\mathbb{P}^d$. -/
def extFlagMonomial {d : ℕ} (Y : Fin (d + 1)) (m : ℕ) (β : MonomialIdx Y.1 m) : MonomialIdx d m :=
  ⟨fun j ↦ if h : j.1 < Y.1 + 1 then β.1 ⟨j.1, h⟩ else 0, by
    rw [Finset.Nat.mem_antidiagonalTuple,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (d + 1) ↦ j.1 < Y.1 + 1)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ ¬ j.1 < Y.1 + 1),
        (if h : j.1 < Y.1 + 1 then β.1 ⟨j.1, h⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.1 < Y.1 + 1),
        (if h : j.1 < Y.1 + 1 then β.1 ⟨j.1, h⟩ else 0)) = ∑ i : Fin (Y.1 + 1), β.1 i :=
      (Finset.sum_bij (fun (i : Fin (Y.1 + 1)) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 Y.2⟩ : Fin (d + 1)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by simp [i.2])).symm
    rw [hzero, add_zero, hbij, Finset.Nat.mem_antidiagonalTuple.mp β.2]⟩

private lemma extFlagMonomial_injective {d : ℕ} (Y : Fin (d + 1)) (m : ℕ) :
    Function.Injective (extFlagMonomial Y m) := fun _ _ h ↦ Subtype.ext <| funext fun i ↦ by
  have hi := congrFun (congrArg Subtype.val h) ⟨i.1, lt_of_lt_of_le i.2 Y.2⟩
  have hi' : i.1 < Y.1 + 1 := i.2
  simpa only [extFlagMonomial, hi', ↓reduceDIte] using hi

/-- Pullback section restriction map along $\mathbb{P}^Y_{\mathbb{Z}} \hookrightarrow
\mathbb{P}^d_{\mathbb{Z}}$. -/
def projectiveFlagResMap (d : ℕ) (Y : Fin (d + 1)) (m : ℕ) :
    (Fin (numberFieldRank ℚ) × MonomialIdx d m → ℝ) →ₗ[ℤ]
      (Fin (numberFieldRank ℚ) × MonomialIdx Y.1 m → ℝ) where
  toFun s p := s (p.1, extFlagMonomial Y m p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `IsHorizontalDivisorBezout` holds on `projectiveFlagLattice d c` for all `d` and `c`. -/
theorem isHorizontalDivisorBezout_projectiveFlag (d : ℕ) (c : ℝ) :
    IsHorizontalDivisorBezout (Fin.last d) (fun Y : Fin (d + 1) ↦ Y.1 + 1)
      (fun _ ↦ 1) (fun Y ↦ ((Y.1 + 1 : ℕ) : ℝ) * c)
      (projectiveFlagLattice d c) (projectiveFlagResMap d) := by
  intro Y
  filter_upwards [eventually_ge_atTop 1] with m _
  let k₀ : Fin (numberFieldRank ℚ) := ⟨0, by simp [numberFieldRank_rat]⟩
  refine ⟨?_, fun s hs hne ↦ ?_⟩
  · let β₀ : MonomialIdx Y.1 m := pureCoordMonomial Y.1 0 m
    refine ⟨projectiveSectionBasis ℚ d (fun _ ↦ c) m (k₀, extFlagMonomial Y m β₀),
      Submodule.subset_span ⟨(k₀, extFlagMonomial Y m β₀), rfl⟩, fun h0 ↦ ?_⟩
    have heval : exp (-monomialWeight (fun _ ↦ c) (extFlagMonomial Y m β₀)) *
        integerCoordBasis ℚ k₀ k₀ = 0 := by
      simpa [projectiveFlagResMap, projectiveSectionBasis_apply] using congrFun h0 (k₀, β₀)
    have hb_ne : integerCoordBasis ℚ k₀ k₀ ≠ 0 := fun hb0 ↦ by
      simpa [hb0] using abs_integerCoordBasis_rat_apply k₀ k₀
    exact mul_ne_zero (exp_pos _).ne' hb_ne heval
  · have ht_mem : projectiveFlagResMap d Y m s ∈ projectiveFlagLattice d c Y m := by
      change s ∈ (projectiveFlagLattice d c Y m).comap (projectiveFlagResMap d Y m)
      refine (Submodule.span_le.mpr ?_) hs
      rintro _ ⟨⟨i, α⟩, rfl⟩
      change projectiveFlagResMap d Y m (projectiveSectionBasis ℚ d (fun _ ↦ c) m (i, α)) ∈
        projectiveSectionLattice ℚ Y.1 (fun _ ↦ c) m
      classical
      by_cases hα : ∃ β : MonomialIdx Y.1 m, extFlagMonomial Y m β = α
      · obtain ⟨β₀, rfl⟩ := hα
        have heq : projectiveFlagResMap d Y m
            (projectiveSectionBasis ℚ d (fun _ ↦ c) m (i, extFlagMonomial Y m β₀)) =
            projectiveSectionBasis ℚ Y.1 (fun _ ↦ c) m (i, β₀) := by
          ext ⟨k, β⟩
          simp only [projectiveFlagResMap, LinearMap.coe_mk, AddHom.coe_mk,
            projectiveSectionBasis_apply, (extFlagMonomial_injective Y m).eq_iff,
            monomialWeight_const]
        exact heq ▸ Submodule.subset_span ⟨(i, β₀), rfl⟩
      · have hzero : projectiveFlagResMap d Y m
            (projectiveSectionBasis ℚ d (fun _ ↦ c) m (i, α)) = 0 := by
          ext ⟨k, β⟩
          have hne' : extFlagMonomial Y m β ≠ α := fun h ↦ hα ⟨β, h⟩
          simp [projectiveFlagResMap, projectiveSectionBasis_apply, hne']
        exact hzero ▸ Submodule.zero_mem _
    obtain ⟨⟨k, β⟩, hβ_ne⟩ : ∃ p, projectiveFlagResMap d Y m s p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hexp_le : exp (-(m : ℝ) * c) ≤ ‖projectiveFlagResMap d Y m s‖ := by
      have h1 := exp_neg_weight_le_abs_of_mem_rat ht_mem hβ_ne
      rw [monomialWeight_const, ← neg_mul] at h1
      exact h1.trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ (k, β))
    have hlog_le : -log ‖projectiveFlagResMap d Y m s‖ ≤ (m : ℝ) * c := by
      linarith [log_exp (-(m : ℝ) * c) ▸ log_le_log (exp_pos _) hexp_le]
    rcases Y with ⟨_ | r', hr⟩
    · refine ⟨∅, fun _ ↦ 0, fun _ hZ ↦ (Finset.notMem_empty _ hZ).elim, ?_⟩
      simp only [Finset.sum_empty, add_zero, one_mul, zero_add, Nat.cast_one]
      linarith
    · let Z₀ : Fin (d + 1) := ⟨r', by omega⟩
      refine ⟨{Z₀}, fun _ ↦ (m : ℝ), fun Z hZ ↦ ?_, ?_⟩
      · rw [Finset.mem_singleton.mp hZ]
        exact ⟨Nat.lt_succ_self (r' + 1), Nat.cast_nonneg m⟩
      · simp only [Finset.sum_singleton, one_mul, Z₀]
        push_cast
        linarith

private noncomputable def monomialPushMap {r₁ r₂ b m : ℕ} (c : ℝ) (s : ℕ) (z : ℤ)
    (emb : MonomialIdx r₁ b → MonomialIdx r₂ m) :
    (Fin (numberFieldRank ℚ) × MonomialIdx r₁ b → ℝ) →ₗ[ℝ]
      (Fin (numberFieldRank ℚ) × MonomialIdx r₂ m → ℝ) where
  toFun u q := by
    classical
    exact if h : ∃ β, emb β = q.2 then (z : ℝ) * exp (-(s : ℝ) * c) * u (q.1, h.choose) else 0
  map_add' _ _ := funext fun _ ↦ by
    dsimp only [Pi.add_apply]
    split_ifs
    · ring
    · ring
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · ring
    · ring

private lemma monomialPushMap_props {r₁ r₂ m s : ℕ} (hsm : s ≤ m) (c : ℝ) (z : ℤ)
    {emb : MonomialIdx r₁ (m - s) → MonomialIdx r₂ m} (hinj : Function.Injective emb) :
    (∀ u ∈ projectiveSectionLattice ℚ r₁ (fun _ ↦ c) (m - s),
      monomialPushMap c s z emb u ∈ projectiveSectionLattice ℚ r₂ (fun _ ↦ c) m) ∧
    (∀ u, ‖monomialPushMap c s z emb u‖ ≤ |(z : ℝ)| * exp (-(s : ℝ) * c) * ‖u‖) ∧
    ∀ (u : Fin (numberFieldRank ℚ) × MonomialIdx r₁ (m - s) → ℝ) k β,
      monomialPushMap c s z emb u (k, emb β) = (z : ℝ) * exp (-(s : ℝ) * c) * u (k, β) := by
  refine ⟨fun u hu ↦ ?_, fun u ↦ ?_, fun u k β ↦ ?_⟩
  · change u ∈ (projectiveSectionLattice ℚ r₂ (fun _ ↦ c) m).comap
      ((monomialPushMap c s z emb).restrictScalars ℤ)
    refine (Submodule.span_le.mpr ?_) hu
    rintro _ ⟨⟨i, β⟩, rfl⟩
    change monomialPushMap c s z emb (projectiveSectionBasis ℚ r₁ (fun _ ↦ c) (m - s) (i, β)) ∈
      projectiveSectionLattice ℚ r₂ (fun _ ↦ c) m
    have heq : monomialPushMap c s z emb
        (projectiveSectionBasis ℚ r₁ (fun _ ↦ c) (m - s) (i, β)) =
        z • projectiveSectionBasis ℚ r₂ (fun _ ↦ c) m (i, emb β) := by
      ext ⟨k, γ⟩
      classical
      simp only [monomialPushMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, zsmul_eq_mul,
        projectiveSectionBasis_apply, monomialWeight_const]
      by_cases h : ∃ β', emb β' = γ
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        have hiff : h.choose = β ↔ γ = emb β :=
          ⟨fun hc ↦ h.choose_spec.symm.trans (congrArg emb hc),
           fun hγ ↦ hinj (h.choose_spec.trans hγ)⟩
        simp only [hiff]
        split_ifs
        · have hm_eq : -((m : ℝ) * c) = -(s : ℝ) * c + -(((m - s : ℕ) : ℝ) * c) := by
            rw [Nat.cast_sub hsm]
            ring
          rw [hm_eq, exp_add]
          ring
        · ring
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        have hne : γ ≠ emb β := fun hγ ↦ h ⟨β, hγ.symm⟩
        simp [hne]
    exact heq ▸ Submodule.smul_mem _ z (Submodule.subset_span ⟨(i, emb β), rfl⟩)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)
      (norm_nonneg u))).mpr fun ⟨k, γ⟩ ↦ ?_
    classical
    simp only [monomialPushMap, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm u (k, h.choose))
        (mul_nonneg (abs_nonneg _) (exp_pos _).le)
    · simp [mul_nonneg (mul_nonneg (abs_nonneg (z : ℝ)) (exp_pos _).le) (norm_nonneg u)]
  · classical
    simp only [monomialPushMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hex : ∃ β', emb β' = emb β := ⟨β, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), hinj hex.choose_spec]

private def addToMonomial {r p m : ℕ} (hpm : p ≤ m) (α₀ : MonomialIdx r p)
    (β : MonomialIdx r (m - p)) : MonomialIdx r m :=
  ⟨fun i ↦ α₀.1 i + β.1 i, by
    rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_add_distrib,
      Finset.Nat.mem_antidiagonalTuple.mp α₀.2, Finset.Nat.mem_antidiagonalTuple.mp β.2]
    omega⟩

private def insCoordMonomial {r' m t : ℕ} (htm : t ≤ m) (idx : Fin (r' + 2))
    (δ : MonomialIdx r' (m - t)) : MonomialIdx (r' + 1) m :=
  ⟨idx.insertNth (α := fun _ ↦ ℕ) t δ.1, by
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succAbove _ idx,
      Fin.insertNth_apply_same (α := fun _ ↦ ℕ)]
    have htail : (∑ s : Fin (r' + 1),
        idx.insertNth (α := fun _ ↦ ℕ) t δ.1 (idx.succAbove s)) = ∑ s : Fin (r' + 1), δ.1 s :=
      Finset.sum_congr rfl fun s _ ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) idx t δ.1 s
    rw [htail, Finset.Nat.mem_antidiagonalTuple.mp δ.2]
    omega⟩

/-- `IsCartierDivisorDevisage` holds on `projectiveFlagLattice d c` for all `d` and `c`. -/
theorem isCartierDivisorDevisage_projectiveFlag (d : ℕ) (c : ℝ) :
    IsCartierDivisorDevisage (fun Y : Fin (d + 1) ↦ Y.1 + 1) (projectiveFlagLattice d c) := by
  intro Y
  refine ⟨1, 0, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with p _ s₁ hs₁ hs₁_ne
  obtain ⟨⟨k₁, α₀⟩, hα₀_ne⟩ : ∃ q, s₁ q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs₁_ne (funext hall)
  obtain ⟨z₀, hz₀_val, hz₀_abs⟩ := ratSection_coord_int_repr hs₁ k₁ α₀
  rw [monomialWeight_const, ← neg_mul] at hz₀_val hz₀_abs
  have hz₀_ne : (z₀ : ℝ) ≠ 0 := fun h0 ↦ hα₀_ne (by simp [hz₀_val, h0])
  have hz₀_le : |(z₀ : ℝ)| * exp (-(p : ℝ) * c) ≤ ‖s₁‖ :=
    hz₀_abs.symm.trans_le (Real.norm_eq_abs _ ▸ norm_le_pi_norm s₁ (k₁, α₀))
  let mulS₁ : ∀ m : ℕ, (Fin (numberFieldRank ℚ) × MonomialIdx Y.1 (m - p) → ℝ) →ₗ[ℝ]
      (Fin (numberFieldRank ℚ) × MonomialIdx Y.1 m → ℝ) := fun m ↦
    if hpm : p ≤ m then monomialPushMap c p z₀ (addToMonomial hpm α₀) else 0
  have hadd_inj : ∀ {m : ℕ} (hpm : p ≤ m), Function.Injective (addToMonomial hpm α₀) :=
    fun _ _ _ h ↦ Subtype.ext <| funext fun idx ↦
      Nat.add_left_cancel (congrFun (congrArg Subtype.val h) idx)
  have hmul_props : ∀ m : ℕ, p ≤ m →
      (∀ u ∈ projectiveFlagLattice d c Y (m - p), mulS₁ m u ∈ projectiveFlagLattice d c Y m) ∧
      ∀ u, ‖mulS₁ m u‖ ≤ 1 * ((p + 1 : ℕ) : ℝ) ^ 0 * ‖s₁‖ * ‖u‖ := fun m hpm ↦ by
    have hp_m := monomialPushMap_props hpm c z₀ (hadd_inj hpm)
    simp only [mulS₁, dite_eq_left_of_eq_true (eq_true hpm), pow_zero, one_mul]
    exact ⟨hp_m.1, fun u ↦ (hp_m.2.1 u).trans (mul_le_mul_of_nonneg_right hz₀_le (norm_nonneg u))⟩
  rcases Y with ⟨_ | r', hr⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, p, 1, 0, mulS₁, fun j ↦ Fin.elim0 j,
      zero_lt_one, le_rfl, fun j ↦ Fin.elim0 j, hmul_props, fun j ↦ Fin.elim0 j, fun m hpm w ↦ ?_⟩
    let β₀ : MonomialIdx 0 (m - p) := pureCoordMonomial 0 0 (m - p)
    refine ⟨fun q ↦ ((z₀ : ℝ) * exp (-(p : ℝ) * c))⁻¹ * w (q.1, addToMonomial hpm α₀ β₀),
      fun j ↦ Fin.elim0 j, ?_⟩
    ext ⟨k, γ⟩
    have hγ : γ = addToMonomial hpm α₀ β₀ := Subtype.ext <| funext fun idx ↦ by
      have hi0 : idx = 0 := Fin.ext (Nat.lt_one_iff.mp idx.2)
      subst hi0
      have h1 : γ.1 0 = m := by simpa using Finset.Nat.mem_antidiagonalTuple.mp γ.2
      have h2 : (addToMonomial hpm α₀ β₀).1 0 = m := by
        simpa using Finset.Nat.mem_antidiagonalTuple.mp (addToMonomial hpm α₀ β₀).2
      omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mulS₁,
      dite_eq_left_of_eq_true (eq_true hpm), hγ,
      (monomialPushMap_props hpm c z₀ (hadd_inj hpm)).2.2]
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hz₀_ne (exp_pos _).ne'), one_mul]
  · let Z₀ : Fin (d + 1) := ⟨r', by omega⟩
    let eK : Fin ((r' + 2) * p) ≃ Fin (r' + 2) × Fin p := finProdFinEquiv.symm
    let shift : Fin ((r' + 2) * p) → ℕ := fun j ↦ (eK j).2.1
    let liftMap : ∀ (j : Fin ((r' + 2) * p)) (m : ℕ),
        (Fin (numberFieldRank ℚ) × MonomialIdx r' (m - shift j) → ℝ) →ₗ[ℝ]
          (Fin (numberFieldRank ℚ) × MonomialIdx (r' + 1) m → ℝ) := fun j m ↦
      if htm : shift j ≤ m then monomialPushMap c (shift j) 1 (insCoordMonomial htm (eK j).1)
      else 0
    have hins_inj : ∀ (j : Fin ((r' + 2) * p)) {m : ℕ} (htm : shift j ≤ m),
        Function.Injective (insCoordMonomial htm (eK j).1) :=
      fun j _ _ _ _ h ↦ Subtype.ext <| funext fun s ↦ by
        simpa [insCoordMonomial] using congrFun (congrArg Subtype.val h) ((eK j).1.succAbove s)
    refine ⟨(r' + 2) * p, fun _ ↦ Z₀, shift, p, exp ((p : ℝ) * |c|), 0, mulS₁, liftMap,
      exp_pos _, le_rfl, fun j ↦ ⟨Nat.lt_succ_self (r' + 1), Nat.le_of_lt (eK j).2.2⟩,
      hmul_props, fun j m hpm ↦ ?_, fun m hpm w ↦ ?_⟩
    · have htm : shift j ≤ m := (Nat.le_of_lt (eK j).2.2).trans hpm
      have hp_l := monomialPushMap_props htm c 1 (hins_inj j htm)
      simp only [liftMap, dite_eq_left_of_eq_true (eq_true htm), pow_zero, mul_one]
      refine ⟨hp_l.1, fun v ↦ (hp_l.2.1 v).trans ?_⟩
      rw [Int.cast_one, abs_one, one_mul]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg v)
      have hsh : (shift j : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.le_of_lt (eK j).2.2
      have habs : |-(shift j : ℝ) * c| = (shift j : ℝ) * |c| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (le_abs_self _).trans (habs ▸ mul_le_mul_of_nonneg_right hsh (abs_nonneg c))
    · classical
      have hα_le_p : ∀ idx : Fin (r' + 2), α₀.1 idx ≤ p := fun idx ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)).trans_eq
          (Finset.Nat.mem_antidiagonalTuple.mp α₀.2)
      let jOf : ∀ γ : MonomialIdx (r' + 1) m,
          (∃ idx, γ.1 idx < α₀.1 idx) → Fin ((r' + 2) * p) :=
        fun γ h ↦ eK.symm (h.choose, ⟨γ.1 h.choose, lt_of_lt_of_le h.choose_spec (hα_le_p _)⟩)
      let u : Fin (numberFieldRank ℚ) × MonomialIdx (r' + 1) (m - p) → ℝ :=
        fun q ↦ ((z₀ : ℝ) * exp (-(p : ℝ) * c))⁻¹ * w (q.1, addToMonomial hpm α₀ q.2)
      let v : ∀ j : Fin ((r' + 2) * p),
          Fin (numberFieldRank ℚ) × MonomialIdx r' (m - shift j) → ℝ := fun j q ↦
        let γ := insCoordMonomial ((Nat.le_of_lt (eK j).2.2).trans hpm) (eK j).1 q.2
        if h : ∃ idx, γ.1 idx < α₀.1 idx then
          if j = jOf γ h then exp ((shift j : ℝ) * c) * w (q.1, γ) else 0
        else 0
      refine ⟨u, v, ?_⟩
      ext ⟨k, γ⟩
      simp only [Pi.add_apply, Finset.sum_apply]
      by_cases hlt : ∃ idx : Fin (r' + 2), γ.1 idx < α₀.1 idx
      · have hno_add : ¬ ∃ β, addToMonomial hpm α₀ β = γ := by
          rintro ⟨β, hβ⟩
          have hi := congrFun (congrArg Subtype.val hβ) hlt.choose
          dsimp only [addToMonomial] at hi
          have := hlt.choose_spec
          omega
        have hmul0 : mulS₁ m u (k, γ) = 0 := by
          simp only [mulS₁, dite_eq_left_of_eq_true (eq_true hpm), monomialPushMap,
            LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right_of_eq_false (eq_false hno_add)]
        let j₀ : Fin ((r' + 2) * p) := jOf γ hlt
        have heK₀ : eK j₀ =
            (hlt.choose, ⟨γ.1 hlt.choose, lt_of_lt_of_le hlt.choose_spec (hα_le_p _)⟩) :=
          eK.apply_symm_apply _
        have hsh₀ : shift j₀ = γ.1 hlt.choose := by simp [shift, heK₀]
        let htm₀ : shift j₀ ≤ m := (Nat.le_of_lt (eK j₀).2.2).trans hpm
        have hsum0 : ∑ j : Fin ((r' + 2) * p), liftMap j m (v j) (k, γ) =
            liftMap j₀ m (v j₀) (k, γ) :=
          Finset.sum_eq_single j₀ (fun j _ hj ↦ by
            have htm : shift j ≤ m := (Nat.le_of_lt (eK j).2.2).trans hpm
            simp only [liftMap, dite_eq_left_of_eq_true (eq_true htm), monomialPushMap,
              LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hex
            · dsimp only [v]
              rw [hex.choose_spec, dite_eq_left_of_eq_true (eq_true hlt)]
              simp [j₀, hj]
            · rfl) (fun hj ↦ (hj (Finset.mem_univ j₀)).elim)
        let δ₀ : MonomialIdx r' (m - shift j₀) := ⟨fun s ↦ γ.1 (hlt.choose.succAbove s), by
          rw [Finset.Nat.mem_antidiagonalTuple]
          have hsum : ∑ i : Fin (r' + 2), γ.1 i = m := Finset.Nat.mem_antidiagonalTuple.mp γ.2
          rw [Fin.sum_univ_succAbove γ.1 hlt.choose, ← hsh₀] at hsum
          exact Nat.eq_sub_of_add_eq' hsum⟩
        have hδ₀_emb : insCoordMonomial htm₀ (eK j₀).1 δ₀ = γ := Subtype.ext <| funext fun s ↦ by
          have hfst : (eK j₀).1 = hlt.choose := congrArg Prod.fst heK₀
          dsimp only [insCoordMonomial]
          rw [hfst]
          exact hlt.choose.succAboveCases (by simp [hsh₀]) (fun _ ↦ by simp [δ₀]) s
        have hv₀ : v j₀ (k, δ₀) = exp ((shift j₀ : ℝ) * c) * w (k, γ) := by
          dsimp only [v]
          rw [hδ₀_emb, dite_eq_left_of_eq_true (eq_true hlt)]
          simp [j₀]
        rw [hmul0, zero_add, hsum0]
        simp only [liftMap, dite_eq_left_of_eq_true (eq_true htm₀)]
        rw [← hδ₀_emb, (monomialPushMap_props htm₀ c 1 (hins_inj j₀ htm₀)).2.2, hv₀,
          Int.cast_one, one_mul, ← mul_assoc, ← exp_add]
        have hneg_cancel : -(shift j₀ : ℝ) * c + (shift j₀ : ℝ) * c = 0 := by ring
        rw [hneg_cancel, exp_zero, one_mul, hδ₀_emb]
      · have hle : ∀ idx, α₀.1 idx ≤ γ.1 idx := fun idx ↦ Nat.le_of_not_lt fun h ↦ hlt ⟨idx, h⟩
        let β : MonomialIdx (r' + 1) (m - p) := ⟨fun i ↦ γ.1 i - α₀.1 i, by
          rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_tsub_distrib _ (fun i _ ↦ hle i),
            Finset.Nat.mem_antidiagonalTuple.mp γ.2, Finset.Nat.mem_antidiagonalTuple.mp α₀.2]⟩
        have hemb : addToMonomial hpm α₀ β = γ := Subtype.ext <| funext fun idx ↦ by
          dsimp only [addToMonomial, β]
          have := hle idx
          omega
        have hmul_val : mulS₁ m u (k, γ) = w (k, γ) := by
          simp only [mulS₁, dite_eq_left_of_eq_true (eq_true hpm)]
          rw [← hemb, (monomialPushMap_props hpm c z₀ (hadd_inj hpm)).2.2]
          dsimp only [u]
          rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hz₀_ne (exp_pos _).ne'), one_mul]
        have hsum0 : ∑ j : Fin ((r' + 2) * p), liftMap j m (v j) (k, γ) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have htm : shift j ≤ m := (Nat.le_of_lt (eK j).2.2).trans hpm
            simp only [liftMap, dite_eq_left_of_eq_true (eq_true htm), monomialPushMap,
              LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hex
            · simp only [v, hex.choose_spec, dite_eq_right_of_eq_false (eq_false hlt), mul_zero]
            · rfl
        rw [hmul_val, hsum0, add_zero]

/-- Closed `0`-binder ground witness (`d = 2` threefold flag) for `IsHorizontalDivisorBezout`. -/
theorem isHorizontalDivisorBezout_threefoldFlag :
    IsHorizontalDivisorBezout (Fin.last 2) (fun Y : Fin 3 ↦ Y.1 + 1)
      (fun _ ↦ 1) (fun Y ↦ ((Y.1 + 1 : ℕ) : ℝ) * 1)
      (projectiveFlagLattice 2 1) (projectiveFlagResMap 2) :=
  isHorizontalDivisorBezout_projectiveFlag 2 1

/-- Closed `0`-binder ground witness (`d = 3` fourfold flag) for `IsHorizontalDivisorBezout`. -/
theorem isHorizontalDivisorBezout_fourfoldFlag :
    IsHorizontalDivisorBezout (Fin.last 3) (fun Y : Fin 4 ↦ Y.1 + 1)
      (fun _ ↦ 1) (fun Y ↦ ((Y.1 + 1 : ℕ) : ℝ) * 2)
      (projectiveFlagLattice 3 2) (projectiveFlagResMap 3) :=
  isHorizontalDivisorBezout_projectiveFlag 3 2

/-- Closed `0`-binder ground witness (`d = 2` threefold flag) for `IsCartierDivisorDevisage`. -/
theorem isCartierDivisorDevisage_threefoldFlag :
    IsCartierDivisorDevisage (fun Y : Fin 3 ↦ Y.1 + 1) (projectiveFlagLattice 2 1) :=
  isCartierDivisorDevisage_projectiveFlag 2 1

/-- Closed `0`-binder ground witness (`d = 3` fourfold flag) for `IsCartierDivisorDevisage`. -/
theorem isCartierDivisorDevisage_fourfoldFlag :
    IsCartierDivisorDevisage (fun Y : Fin 4 ↦ Y.1 + 1) (projectiveFlagLattice 3 2) :=
  isCartierDivisorDevisage_projectiveFlag 3 2

/-- Direct instantiation of `zhang_arithmetic_nakai_moishezon_iff` on `projectiveFlagLattice d c`
for arbitrary `d : ℕ` and `c : ℝ` (jointly non-vacuous for `0 < c` and `c ≤ 0`). -/
theorem zhang_nakai_projectiveFlag_iff (d : ℕ) (c : ℝ) :
    (∀ Y : Fin (d + 1), 0 < ((Y.1 + 1 : ℕ) : ℝ) * c) ↔
      IsEventuallySmallGenerated (projectiveFlagLattice d c (Fin.last d)) := by
  refine zhang_arithmetic_nakai_moishezon_iff (Fin.last d) (fun Y ↦ Y.1 + 1) (fun _ ↦ 1)
    (fun Y ↦ ((Y.1 + 1 : ℕ) : ℝ) * c) (fun _ _ ↦ volume) (projectiveFlagLattice d c)
    (projectiveFlagResMap d) (fun Y ↦ Nat.succ_pos Y.1) (fun _ ↦ zero_lt_one)
    (fun Y m s _ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr fun p ↦
      norm_le_pi_norm s (p.1, extFlagMonomial Y m p.2))
    (isHorizontalDivisorBezout_projectiveFlag d c) (fun Y ↦ ?_) (fun Y ↦ ?_)
    (isCartierDivisorDevisage_projectiveFlag d c)
  · rcases eq_zero_or_pos Y.1 with h0 | hpos
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      rw [Nat.add_sub_cancel, h0, latticeRank_projectiveSectionSpace, numberFieldRank_rat]
      simp
    · have htend := tendsto_hilbertRank_div_pow hpos (isHilbertRankAsymptotic_mul_choose 1 Y.1)
      rw [Nat.cast_one] at htend
      refine htend.congr fun m ↦ ?_
      rw [Nat.add_sub_cancel, latticeRank_projectiveSectionSpace, numberFieldRank_rat]
  · have hfn : (fun m ↦ minkowskiEulerChar (projectiveFlagLattice d c Y m) volume) =
        fun m ↦ covolumeEulerChar (projectiveSectionLattice ℚ Y.1 (fun _ ↦ c) m) volume :=
      funext fun _ ↦ minkowskiEulerChar_pi_eq_covolumeEulerChar _
    rw [Nat.add_sub_cancel, hfn]
    have hgs := isArithmeticHilbertSamuel_projectiveSectionLattice ℚ Y.1 (fun _ ↦ c)
    have hsum : (numberFieldRank ℚ : ℝ) * (∑ _ : Fin (Y.1 + 1), c) = ((Y.1 + 1 : ℕ) : ℝ) * c := by
      rw [numberFieldRank_rat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rwa [hsum] at hgs

end ProjectiveNakaiAndSharpness

end AlgebraicGeometry.Arakelov
