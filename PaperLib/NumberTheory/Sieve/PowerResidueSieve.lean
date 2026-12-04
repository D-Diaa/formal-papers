module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Koymans–Rome Bilinear Large Sieve for Power-Residue Kernels over Number Fields

This module formalizes the bilinear large sieve of P. Koymans and N. Rome (2024), *Compositio
Mathematica* 160, 1304–1348, Proposition 4.3 (building on P. Koymans and D. Milovic (2019),
*IMRN* 23, 7406–7427, §3.3), together with fundamental-domain finiteness, unit-rank-zero
specializations, an unconditional small-$X$ bound over $\mathbb{Q}$, and a hypothesis-sharpness
counterexample under standard Lean axioms.

## Main declarations

- `PaperLib.LargeSieve.coprimeSubmonoid`: nonzero algebraic integers coprime to $M \in \mathbb{N}$.
- `PaperLib.LargeSieve.FreeUnitBasis`, `PaperLib.LargeSieve.unitLogProj`,
  `PaperLib.LargeSieve.coneFundDomain`,
  `PaperLib.LargeSieve.existsUnique_vOrbit_mem_coneFundDomain`,
  `PaperLib.LargeSieve.finite_normBoundedTranslate`,
  `PaperLib.LargeSieve.normBoundedTranslateFinset`: unit bases, logarithmic projection, cone
  fundamental domains, unique orbit representatives, and finite norm-bounded translates (standard
  Lean axioms).
- `PaperLib.LargeSieve.coprimeModulusFinset`, `PaperLib.LargeSieve.evalKernelMod`,
  `PaperLib.LargeSieve.IsPowerResidueKernel`, `PaperLib.LargeSieve.coprimeTranslateFinset`,
  `PaperLib.LargeSieve.bilinearKernelSum`: power-residue kernel axioms and congruence-restricted
  bilinear sums.
- `PaperLib.LargeSieve.koymans_rome_bilinear_large_sieve`,
  `PaperLib.LargeSieve.koymans_rome_bilinear_large_sieve_rank_zero`: canonical `megatheorem` and its
  `@[megatheorem_corollary]` specialization to unit-rank-zero number fields.
- `PaperLib.LargeSieve.rat_bilinear_large_sieve_small_left`,
  `PaperLib.LargeSieve.exists_not_bilinear_bound_without_bad_count`: unconditional small-$X$ bound
  over $\mathbb{Q}$ and bad-modulus sparsity sharpness counterexample under standard Lean axioms.
-/

public section

open scoped NumberField

universe u

namespace PaperLib.LargeSieve

section CoprimeSubmonoid

/-- Multiplicative submonoid of nonzero algebraic integers in $\mathcal{O}_K$ coprime to
$\langle M \rangle$. -/
def coprimeSubmonoid (K : Type u) [Field K] [NumberField K] (M : ℕ) : Submonoid (𝓞 K) where
  carrier := {α : 𝓞 K | α ≠ 0 ∧ IsCoprime (Ideal.span {α}) (Ideal.span {(M : 𝓞 K)})}
  one_mem' := ⟨one_ne_zero, Ideal.isCoprime_iff_sup_eq.mpr (by simp [Ideal.span_singleton_one])⟩
  mul_mem' := fun {α β} ⟨hα0, hα⟩ ⟨hβ0, hβ⟩ ↦
    ⟨mul_ne_zero hα0 hβ0, Ideal.span_singleton_mul_span_singleton α β ▸ hα.mul_left hβ⟩

/-- Carrier characterization of `PaperLib.LargeSieve.coprimeSubmonoid`. -/
theorem coprimeSubmonoid_def (K : Type u) [Field K] [NumberField K] (M : ℕ) :
    (coprimeSubmonoid K M : Set (𝓞 K)) =
      {α : 𝓞 K | α ≠ 0 ∧ IsCoprime (Ideal.span {α}) (Ideal.span {(M : 𝓞 K)})} := by rfl

variable {K : Type u} [Field K] [NumberField K]

@[simp, grind =]
theorem mem_coprimeSubmonoid_iff {M : ℕ} {α : 𝓞 K} :
    α ∈ coprimeSubmonoid K M ↔
      α ≠ 0 ∧ IsCoprime (Ideal.span {α}) (Ideal.span {(M : 𝓞 K)}) := by rfl

/-- The absolute norm of $\langle w \rangle$ is at least $1$ for any $w$ in
`PaperLib.LargeSieve.coprimeSubmonoid`. -/
theorem pos_absNorm_of_mem_coprimeSubmonoid {M : ℕ} (w : coprimeSubmonoid K M) :
    1 ≤ Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) :=
  Nat.pos_of_ne_zero <| by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact w.2.1

/-- For $w \in \mathrm{coprimeSubmonoid}$, the ideal norm $N(\langle w \rangle)$ is coprime to
$M$. -/
theorem coprime_absNorm_of_mem_coprimeSubmonoid {M : ℕ} (w : coprimeSubmonoid K M) :
    (Ideal.absNorm (Ideal.span {(w : 𝓞 K)})).Coprime M := by
  by_contra hncop
  obtain ⟨p, hp, hpN, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  obtain ⟨P, hPmax, hPunder, hPdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (Ideal.span {(w : 𝓞 K)}) hpN
  have hp_mem : ((p : ℤ) : 𝓞 K) ∈ P := by
    simpa [Ideal.mem_comap] using
      (hPunder ▸ Ideal.mem_span_singleton_self (p : ℤ) : (p : ℤ) ∈ P.under ℤ)
  have hMP : Ideal.span {(M : 𝓞 K)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]; obtain ⟨k, rfl⟩ := hpM
    simpa [Nat.cast_mul] using P.mul_mem_right (k : 𝓞 K) (by simpa using hp_mem)
  exact hPmax.ne_top <| top_unique <|
    Ideal.isCoprime_iff_sup_eq.mp w.2.2 ▸ sup_le (Ideal.le_of_dvd hPdvd) hMP

/-- Any nonzero algebraic integer projecting to a unit modulo $M$ lies in `coprimeSubmonoid`. -/
theorem mem_coprimeSubmonoid_of_isUnit_mk {M : ℕ} {w : 𝓞 K} (hw : w ≠ 0)
    (hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) w)) :
    w ∈ coprimeSubmonoid K M := by
  refine ⟨hw, Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.eq_top_iff_one _).mpr ?_)⟩
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(M : 𝓞 K)}) (↑u⁻¹)
  have hmem : a * w - 1 ∈ Ideal.span {(M : 𝓞 K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ha, ← hu, Units.inv_mul,
      sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  exact Submodule.mem_sup.mpr ⟨a * w, Ideal.mem_span_singleton.mpr ⟨a, mul_comm a w⟩,
    -(b * (M : 𝓞 K)), Ideal.mem_span_singleton.mpr ⟨-b, by ring⟩, by linear_combination hb⟩

/-- Any nonzero algebraic integer mapping to $\delta \in (\mathcal{O}_K / \langle M \rangle)^\times$
lies in `PaperLib.LargeSieve.coprimeSubmonoid`. -/
theorem mem_coprimeSubmonoid_of_mk_eq_unit {M : ℕ} {w : 𝓞 K} (hw : w ≠ 0)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ)
    (hδ : Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) w = δ) :
    w ∈ coprimeSubmonoid K M :=
  mem_coprimeSubmonoid_of_isUnit_mk hw (hδ ▸ δ.isUnit)

/-- For $w \in \mathrm{coprimeSubmonoid}$, divisibility by $M \cdot N(\langle w \rangle)$ in
$\mathcal{O}_K$ is equivalent to divisibility by both $N(\langle w \rangle)$ and $M$. -/
theorem dvd_mul_absNorm_iff {M : ℕ} (w : coprimeSubmonoid K M) (x : 𝓞 K) :
    (((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K) ∣ x) ↔
      ((Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : 𝓞 K) ∣ x) ∧ ((M : 𝓞 K) ∣ x) := by
  set N := Ideal.absNorm (Ideal.span {(w : 𝓞 K)})
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨⟨(M : 𝓞 K) * c, by rw [hc]; push_cast; ring⟩,
    ⟨(N : 𝓞 K) * c, by rw [hc]; push_cast; ring⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := (coprime_absNorm_of_mem_coprimeSubmonoid w).isCoprime
  have huvK : (u : 𝓞 K) * (N : 𝓞 K) + (v : 𝓞 K) * (M : 𝓞 K) = 1 := by exact_mod_cast huv
  refine ⟨(u : 𝓞 K) * b + (v : 𝓞 K) * a, ?_⟩
  calc
    x = ((u : 𝓞 K) * (N : 𝓞 K) + (v : 𝓞 K) * (M : 𝓞 K)) * x := by rw [huvK, one_mul]
    _ = (u : 𝓞 K) * (N : 𝓞 K) * ((M : 𝓞 K) * b) +
          (v : 𝓞 K) * (M : 𝓞 K) * ((N : 𝓞 K) * a) := by
      have hx : ((u : 𝓞 K) * (N : 𝓞 K) + (v : 𝓞 K) * (M : 𝓞 K)) * x =
          (u : 𝓞 K) * (N : 𝓞 K) * x + (v : 𝓞 K) * (M : 𝓞 K) * x := by ring
      rw [hx]; nth_rw 1 [hb]; rw [ha]
    _ = ((M * N : ℕ) : 𝓞 K) * ((u : 𝓞 K) * b + (v : 𝓞 K) * a) := by push_cast; ring

end CoprimeSubmonoid

section ConeFundDomain

/-- Torsion-free unit complement generators in $\mathcal{O}_K^\times$ paired with the corresponding
$\mathbb{Z}$-basis of `NumberField.Units.unitLattice K`. -/
structure FreeUnitBasis (K : Type u) [Field K] [NumberField K] where
  /-- Generators of a free complement to $\mu(K)$ inside $\mathcal{O}_K^\times$. -/
  units : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ
  /-- Corresponding $\mathbb{Z}$-basis of the logarithmic unit lattice. -/
  basis : Module.Basis (Fin (NumberField.Units.rank K)) ℤ (NumberField.Units.unitLattice K)
  /-- Compatibility between `basis` and `units` under `NumberField.Units.logEmbedding`. -/
  log_units : ∀ i, (basis i : NumberField.Units.dirichletUnitTheorem.logSpace K) =
    NumberField.Units.logEmbedding K (Additive.ofMul (units i))

/-- Canonical torsion-free unit basis of $K$ from Dirichlet's unit theorem. -/
noncomputable def FreeUnitBasis.canonical (K : Type u) [Field K] [NumberField K] :
    FreeUnitBasis K where
  units := NumberField.Units.fundSystem K
  basis := NumberField.Units.basisUnitLattice K
  log_units i := (NumberField.Units.logEmbedding_fundSystem K i).symm

/-- Canonical `Inhabited` instance on `PaperLib.LargeSieve.FreeUnitBasis`. -/
noncomputable instance instInhabitedFreeUnitBasis (K : Type u) [Field K] [NumberField K] :
    Inhabited (FreeUnitBasis K) := ⟨FreeUnitBasis.canonical K⟩

/-- Trace-normalized logarithmic projection of $\alpha \in \mathcal{O}_K$ into `logSpace K`. -/
noncomputable def unitLogProj (K : Type u) [Field K] [NumberField K] (α : 𝓞 K) :
    NumberField.Units.dirichletUnitTheorem.logSpace K :=
  fun w ↦ (NumberField.InfinitePlace.mult w.val : ℝ) *
    (Real.log (w.val (α : K)) -
      Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / (Module.finrank ℚ K : ℝ))

/-- Definitional formula for `PaperLib.LargeSieve.unitLogProj`. -/
theorem unitLogProj_def (K : Type u) [Field K] [NumberField K] (α : 𝓞 K) :
    unitLogProj K α = fun w ↦ (NumberField.InfinitePlace.mult w.val : ℝ) *
      (Real.log (w.val (α : K)) -
        Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / (Module.finrank ℚ K : ℝ)) := by rfl

variable {K : Type u} [Field K] [NumberField K]

/-- Induced $\mathbb{R}$-basis of `logSpace K` associated to a
`PaperLib.LargeSieve.FreeUnitBasis`. -/
noncomputable def FreeUnitBasis.realBasis (b : FreeUnitBasis K) :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ
      (NumberField.Units.dirichletUnitTheorem.logSpace K) := by
  classical exact b.basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)

@[simp, grind =]
theorem FreeUnitBasis.realBasis_apply (b : FreeUnitBasis K) (i : Fin (NumberField.Units.rank K)) :
    b.realBasis i = NumberField.Units.logEmbedding K (Additive.ofMul (b.units i)) := by
  classical dsimp [realBasis]; rw [Module.Basis.ofZLatticeBasis_apply, b.log_units]

@[simp, grind =]
theorem unitLogProj_zero : unitLogProj K 0 = 0 := by
  ext w; simp [unitLogProj_def]

/-- Pointwise evaluation of `PaperLib.LargeSieve.unitLogProj` at $\alpha \ne 0$. -/
theorem unitLogProj_apply_of_ne_zero {α : 𝓞 K} (_hα : α ≠ 0)
    (w : {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
    unitLogProj K α w =
      (NumberField.InfinitePlace.mult w.val : ℝ) *
        (Real.log (w.val (α : K)) -
          Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / (Module.finrank ℚ K : ℝ)) := by rfl

/-- Multiplying $\alpha \ne 0$ by $u \in \mathcal{O}_K^\times$ translates `unitLogProj` by
`NumberField.Units.logEmbedding K (Additive.ofMul u)`. -/
theorem unitLogProj_unit_mul {α : 𝓞 K} (hα : α ≠ 0) (u : (𝓞 K)ˣ) :
    unitLogProj K ((u : 𝓞 K) * α) =
      NumberField.Units.logEmbedding K (Additive.ofMul u) + unitLogProj K α := by
  have hαK : (α : K) ≠ 0 := NumberField.RingOfIntegers.coe_injective.ne hα
  have hunorm : |(Algebra.norm ℚ (u : K) : ℝ)| = 1 := by exact_mod_cast NumberField.Units.norm K u
  ext w
  rw [Pi.add_apply, unitLogProj_def, unitLogProj_def,
    NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
  dsimp only
  have hcoe : (((u : 𝓞 K) * α : 𝓞 K) : K) = (u : K) * (α : K) := rfl
  rw [hcoe, map_mul, Real.log_mul (NumberField.Units.pos_at_place u w.val).ne'
    (w.val.pos_iff.mpr hαK).ne', map_mul, Rat.cast_mul, abs_mul, hunorm, one_mul]
  ring

@[simp, grind =]
theorem unitLogProj_torsion_mul (t : NumberField.Units.torsion K) (α : 𝓞 K) :
    unitLogProj K (((t : (𝓞 K)ˣ) : 𝓞 K) * α) = unitLogProj K α := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [unitLogProj_unit_mul hα,
      NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr t.2, zero_add]

/-- Fundamental cone domain $\mathcal{F} \subseteq \mathcal{O}_K \setminus \{0\}$ cut out by
half-open coordinates $[0, 1)^{\mathrm{rank}(K)}$ of `unitLogProj` in `b.realBasis`. -/
def coneFundDomain (b : FreeUnitBasis K) : Set (𝓞 K) :=
  {α : 𝓞 K | α ≠ 0 ∧ ∀ i : Fin (NumberField.Units.rank K),
    b.realBasis.repr (unitLogProj K α) i ∈ Set.Ico (0 : ℝ) 1}

/-- Definitional formula for `PaperLib.LargeSieve.coneFundDomain`. -/
theorem coneFundDomain_def (b : FreeUnitBasis K) :
    coneFundDomain b = {α : 𝓞 K | α ≠ 0 ∧ ∀ i : Fin (NumberField.Units.rank K),
      b.realBasis.repr (unitLogProj K α) i ∈ Set.Ico (0 : ℝ) 1} := by rfl

@[grind =]
theorem mem_coneFundDomain_iff {b : FreeUnitBasis K} {α : 𝓞 K} :
    α ∈ coneFundDomain b ↔ α ≠ 0 ∧ ∀ i : Fin (NumberField.Units.rank K),
      b.realBasis.repr (unitLogProj K α) i ∈ Set.Ico (0 : ℝ) 1 := by rfl

/-- When $\mathrm{rank}(\mathcal{O}_K^\times) = 0$, `coneFundDomain` equals
$\{\alpha \in \mathcal{O}_K \mid \alpha \ne 0\}$. -/
theorem coneFundDomain_eq_ne_zero_of_rank_zero (b : FreeUnitBasis K)
    (hr : NumberField.Units.rank K = 0) :
    coneFundDomain b = {α : 𝓞 K | α ≠ 0} := by
  ext α; simp only [mem_coneFundDomain_iff, Set.mem_ofPred, and_iff_left_iff_imp]
  exact fun _ i ↦ Fin.elim0 (hr ▸ i)

private lemma repr_unitLogProj_prod_zpow_mul (b : FreeUnitBasis K)
    (e : Fin (NumberField.Units.rank K) → ℤ) {α : 𝓞 K} (hα : α ≠ 0)
    (i : Fin (NumberField.Units.rank K)) :
    b.realBasis.repr (unitLogProj K (((∏ j, b.units j ^ e j : (𝓞 K)ˣ) : 𝓞 K) * α)) i =
      (e i : ℝ) + b.realBasis.repr (unitLogProj K α) i := by
  rw [unitLogProj_unit_mul hα, map_add, Finsupp.add_apply]; congr 1
  have hlog : NumberField.Units.logEmbedding K (Additive.ofMul (∏ j, b.units j ^ e j)) =
      ∑ j, (e j : ℝ) • b.realBasis j := by
    rw [ofMul_prod, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofMul_zpow, map_zsmul, ← b.realBasis_apply, Int.cast_smul_eq_zsmul]
  rw [hlog, b.realBasis.repr_sum_self]

/-- Every $\alpha \in \mathcal{O}_K \setminus \{0\}$ has a unique free-unit orbit representative
in `PaperLib.LargeSieve.coneFundDomain`. -/
theorem existsUnique_vOrbit_mem_coneFundDomain (b : FreeUnitBasis K) {α : 𝓞 K} (hα : α ≠ 0) :
    ∃! e : Fin (NumberField.Units.rank K) → ℤ,
      (((∏ i, b.units i ^ e i : (𝓞 K)ˣ) : 𝓞 K) * α) ∈ coneFundDomain b := by
  let c : Fin (NumberField.Units.rank K) → ℝ := fun i ↦ b.realBasis.repr (unitLogProj K α) i
  refine ⟨fun i ↦ -⌊c i⌋, ?_, fun e he ↦ ?_⟩
  · dsimp only; rw [mem_coneFundDomain_iff]
    refine ⟨mul_ne_zero (Units.ne_zero _) hα, fun i ↦ ?_⟩
    rw [repr_unitLogProj_prod_zpow_mul b _ hα i, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (c i)], by linarith [Int.lt_floor_add_one (c i)]⟩
  · ext i; have hi := (mem_coneFundDomain_iff.mp he).2 i
    rw [repr_unitLogProj_prod_zpow_mul b e hα i] at hi
    have hfl : ⌊c i⌋ = -e i :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hi.1], by push_cast; linarith [hi.2]⟩
    omega

private lemma coneFundDomain_principal_fiber_finite (b : FreeUnitBasis K) (I : Ideal (𝓞 K)) :
    ({d : 𝓞 K | d ∈ coneFundDomain b ∧ Ideal.span {d} = I}).Finite := by
  classical
  by_cases hne : ({d : 𝓞 K | d ∈ coneFundDomain b ∧ Ideal.span {d} = I}).Nonempty
  · obtain ⟨d₀, hd₀_cone, hd₀_span⟩ := hne
    have hd₀_ne : d₀ ≠ 0 := (mem_coneFundDomain_iff.mp hd₀_cone).1
    refine (Set.finite_univ.image fun ζ : NumberField.Units.torsion K ↦
      (((ζ : (𝓞 K)ˣ) : 𝓞 K) * d₀)).subset fun d ⟨hd_cone, hd_span⟩ ↦ ?_
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp (hd₀_span.trans hd_span.symm)
    have hv_mem : NumberField.Units.logEmbedding K (Additive.ofMul u) ∈
        NumberField.Units.unitLattice K := Submodule.mem_map_of_mem trivial
    let e : Fin (NumberField.Units.rank K) → ℤ := fun i ↦
      b.basis.repr ⟨NumberField.Units.logEmbedding K (Additive.ofMul u), hv_mem⟩ i
    let w_e : (𝓞 K)ˣ := ∏ i, b.units i ^ e i
    let ζ : (𝓞 K)ˣ := u * w_e⁻¹
    have hlog_we : NumberField.Units.logEmbedding K (Additive.ofMul w_e) =
        NumberField.Units.logEmbedding K (Additive.ofMul u) := by
      have hval : ∑ i, e i • (b.basis i : NumberField.Units.dirichletUnitTheorem.logSpace K) =
          NumberField.Units.logEmbedding K (Additive.ofMul u) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, e] using
          congrArg Subtype.val (b.basis.sum_repr ⟨_, hv_mem⟩)
      rw [← hval]; simp only [w_e, ofMul_prod, map_sum, ofMul_zpow, map_zsmul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (e i • ·) (b.log_units i).symm
    have hζ_tors : ζ ∈ NumberField.Units.torsion K := by
      rw [← NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff]
      simp [ζ, ofMul_mul, ofMul_inv, hlog_we]
    have h_eq : d₀ * (u : 𝓞 K) =
        (((⟨ζ, hζ_tors⟩ : NumberField.Units.torsion K) : (𝓞 K)ˣ) : 𝓞 K) * ((w_e : 𝓞 K) * d₀) := by
      have hu_eq : (u : 𝓞 K) = (ζ : 𝓞 K) * (w_e : 𝓞 K) :=
        congrArg Units.val (show u = ζ * w_e by simp [ζ])
      rw [hu_eq]; ring
    have hwe_cone : ((w_e : 𝓞 K) * d₀) ∈ coneFundDomain b := by
      rw [mem_coneFundDomain_iff]; refine ⟨mul_ne_zero w_e.ne_zero hd₀_ne, fun i ↦ ?_⟩
      have hi := (mem_coneFundDomain_iff.mp hd_cone).2 i
      rwa [h_eq, unitLogProj_torsion_mul ⟨ζ, hζ_tors⟩] at hi
    have h0_cone : (((∏ i, b.units i ^ (0 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * d₀) ∈ coneFundDomain b := by
      simp only [zpow_zero, Finset.prod_const_one, Units.val_one, one_mul]; exact hd₀_cone
    have he0 : e = 0 :=
      (existsUnique_vOrbit_mem_coneFundDomain b hd₀_ne).unique hwe_cone h0_cone
    exact ⟨⟨ζ, hζ_tors⟩, Set.mem_univ _, by simp [ζ, w_e, he0, mul_comm]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- For any $t \in \mu(K)$ and $X \in \mathbb{R}$, the set of $\alpha \in t \cdot \mathcal{F}$
with $N(\langle \alpha \rangle) \le X$ is finite. -/
theorem finite_normBoundedTranslate (b : FreeUnitBasis K) (t : NumberField.Units.torsion K)
    (X : ℝ) :
    ({α : 𝓞 K | ∃ d ∈ coneFundDomain b, α = ((t : (𝓞 K)ˣ) : 𝓞 K) * d ∧
      (Ideal.absNorm (Ideal.span {α}) : ℝ) ≤ X}).Finite := by
  by_cases hX : X < 0
  · refine Set.Finite.subset Set.finite_empty fun α ⟨_, _, _, hle⟩ ↦ ?_
    linarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {α}))]
  · push Not at hX
    have hbase : ({d : 𝓞 K | d ∈ coneFundDomain b ∧
        Ideal.absNorm (Ideal.span {d}) ≤ ⌊X⌋₊}).Finite :=
      ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊X⌋₊).biUnion
        fun I _ ↦ coneFundDomain_principal_fiber_finite b I).subset
        fun _ ⟨hd_cone, hd_le⟩ ↦ Set.mem_biUnion hd_le ⟨hd_cone, rfl⟩
    refine (hbase.image fun d ↦ (((t : (𝓞 K)ˣ) : 𝓞 K) * d)).subset ?_
    rintro α ⟨d, hd_cone, rfl, hle⟩
    rw [Ideal.span_singleton_mul_left_unit (Units.isUnit (t : (𝓞 K)ˣ))] at hle
    exact ⟨d, ⟨hd_cone, Nat.le_floor hle⟩, rfl⟩

/-- Finite set of $\alpha \in t \cdot \mathcal{F}$ with $N(\langle \alpha \rangle) \le X$. -/
noncomputable def normBoundedTranslateFinset (b : FreeUnitBasis K)
    (t : NumberField.Units.torsion K) (X : ℝ) : Finset (𝓞 K) :=
  (finite_normBoundedTranslate b t X).toFinset

@[grind =]
theorem mem_normBoundedTranslateFinset_iff {b : FreeUnitBasis K}
    {t : NumberField.Units.torsion K} {X : ℝ} {α : 𝓞 K} :
    α ∈ normBoundedTranslateFinset b t X ↔ ∃ d ∈ coneFundDomain b,
      α = ((t : (𝓞 K)ˣ) : 𝓞 K) * d ∧ (Ideal.absNorm (Ideal.span {α}) : ℝ) ≤ X := by
  change α ∈ (finite_normBoundedTranslate b t X).toFinset ↔ _; exact Set.Finite.mem_toFinset _

/-- Over a unit-rank-zero field, membership in `normBoundedTranslateFinset` reduces to
$\alpha \ne 0 \land N(\langle \alpha \rangle) \le X$. -/
theorem mem_normBoundedTranslateFinset_iff_of_rank_zero (b : FreeUnitBasis K)
    (t : NumberField.Units.torsion K) (hr : NumberField.Units.rank K = 0) {X : ℝ} {α : 𝓞 K} :
    α ∈ normBoundedTranslateFinset b t X ↔
      α ≠ 0 ∧ (Ideal.absNorm (Ideal.span {α}) : ℝ) ≤ X := by
  rw [mem_normBoundedTranslateFinset_iff, coneFundDomain_eq_ne_zero_of_rank_zero b hr]
  refine ⟨fun ⟨d, hd, hα, hle⟩ ↦ ⟨hα ▸ mul_ne_zero (Units.ne_zero _) hd, hle⟩,
    fun ⟨hα, hle⟩ ↦ ⟨(((t : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * α,
      mul_ne_zero (Units.ne_zero _) hα, ?_, hle⟩⟩
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end ConeFundDomain

section KernelAndBilinearSum

variable {K : Type u} [Field K] [NumberField K]

/-- Inclusion of $\langle M \cdot N(\langle w \rangle) \rangle$ into $\langle M \rangle$. -/
theorem span_mul_absNorm_le_span_modulus (M : ℕ) (w : coprimeSubmonoid K M) :
    Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)} ≤
      Ideal.span {(M : 𝓞 K)} :=
  Ideal.span_singleton_le_span_singleton.mpr
    ⟨(Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : 𝓞 K), by push_cast; ring⟩

private lemma finite_coprimeModulusSet (M : ℕ) (w : coprimeSubmonoid K M) :
    ({ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)} |
      1 ≤ M ∧ IsUnit (Ideal.Quotient.factor (span_mul_absNorm_le_span_modulus M w) ξ)}).Finite := by
  by_cases hM : 1 ≤ M
  · set q : ℕ := M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)})
    have hq_pos : 1 ≤ q := Nat.mul_le_mul hM (pos_absNorm_of_mem_coprimeSubmonoid w)
    have hI_ne : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr (by omega)
    have : Finite (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hI_ne
    exact Set.toFinite _
  · exact Set.Finite.subset Set.finite_empty fun _ ⟨hM', _⟩ ↦ (hM hM').elim

/-- Finite set of residue classes modulo $M \cdot N(\langle w \rangle)$ (for $M \ge 1$) projecting
to units modulo $M$. -/
noncomputable def coprimeModulusFinset (M : ℕ) (w : coprimeSubmonoid K M) :
    Finset (𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) :=
  (finite_coprimeModulusSet M w).toFinset

@[simp, grind =]
theorem mem_coprimeModulusFinset_iff {M : ℕ} {w : coprimeSubmonoid K M}
    {ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}} :
    ξ ∈ coprimeModulusFinset M w ↔
      1 ≤ M ∧ IsUnit (Ideal.Quotient.factor (span_mul_absNorm_le_span_modulus M w) ξ) := by
  change ξ ∈ (finite_coprimeModulusSet M w).toFinset ↔ _; exact Set.Finite.mem_toFinset _

/-- Nonzero representative in $\mathcal{O}_K$ of a residue class modulo
$M \cdot N(\langle w \rangle)$ when $M \ge 1$. -/
noncomputable def repOfCoprimeQuotient (M : ℕ) (w : coprimeSubmonoid K M)
    (ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) : 𝓞 K := by
  classical
  exact if Quotient.out ξ = 0 then ((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)
    else Quotient.out ξ

@[simp, grind =]
theorem mk_repOfCoprimeQuotient (M : ℕ) (w : coprimeSubmonoid K M)
    (ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) :
    Ideal.Quotient.mk
      (Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)})
      (repOfCoprimeQuotient M w ξ) = ξ := by
  classical dsimp [repOfCoprimeQuotient]; split_ifs with h0
  · have hout := Ideal.Quotient.mk_out ξ
    rw [h0, map_zero] at hout; rw [← hout, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · exact Ideal.Quotient.mk_out ξ

/-- Every $\xi \in \mathrm{coprimeModulusFinset}\; M\; w$ lifts via `repOfCoprimeQuotient` into
`PaperLib.LargeSieve.coprimeSubmonoid`. -/
theorem repOfCoprimeQuotient_mem_coprimeSubmonoid {M : ℕ} {w : coprimeSubmonoid K M}
    {ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}}
    (hξ : ξ ∈ coprimeModulusFinset M w) :
    repOfCoprimeQuotient M w ξ ∈ coprimeSubmonoid K M := by
  classical obtain ⟨hM, hunit⟩ := mem_coprimeModulusFinset_iff.mp hξ
  have hne : repOfCoprimeQuotient M w ξ ≠ 0 := by
    dsimp [repOfCoprimeQuotient]; split_ifs with h0
    · have hq := Nat.mul_le_mul hM (pos_absNorm_of_mem_coprimeSubmonoid w)
      exact Nat.cast_ne_zero.mpr (by omega)
    · exact h0
  refine mem_coprimeSubmonoid_of_isUnit_mk hne ?_
  rwa [← Ideal.Quotient.factor_mk (span_mul_absNorm_le_span_modulus M w), mk_repOfCoprimeQuotient]

/-- Evaluation of $\gamma(w, \cdot)$ on a residue class modulo $M \cdot N(\langle w \rangle)$. -/
noncomputable def evalKernelMod {M : ℕ}
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (w : coprimeSubmonoid K M)
    (ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) : ℂ := by
  classical
  exact if h : repOfCoprimeQuotient M w ξ ∈ coprimeSubmonoid K M then
    γ w ⟨repOfCoprimeQuotient M w ξ, h⟩ else 0

/-- On `coprimeModulusFinset M w`, `evalKernelMod` evaluates $\gamma(w, \cdot)$ at
`repOfCoprimeQuotient M w ξ`. -/
theorem evalKernelMod_of_mem {M : ℕ}
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (w : coprimeSubmonoid K M)
    {ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}}
    (hξ : ξ ∈ coprimeModulusFinset M w) :
    evalKernelMod γ w ξ =
      γ w ⟨repOfCoprimeQuotient M w ξ, repOfCoprimeQuotient_mem_coprimeSubmonoid hξ⟩ := by
  classical dsimp [evalKernelMod]
  exact dite_eq_left_of_eq_true (eq_true (repOfCoprimeQuotient_mem_coprimeSubmonoid hξ))

/-- Under right periodicity modulo $N(\langle w \rangle)$ and $M$ (with $M \ge 1$),
`evalKernelMod` on the class of any $z \in \mathrm{coprimeSubmonoid}$ equals $\gamma(w, z)$. -/
theorem evalKernelMod_mk {M : ℕ} (hM : 1 ≤ M)
    {γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ}
    (hper : ∀ w z₁ z₂ : coprimeSubmonoid K M,
      ((Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : 𝓞 K) ∣ (z₁ : 𝓞 K) - (z₂ : 𝓞 K)) →
      ((M : 𝓞 K) ∣ (z₁ : 𝓞 K) - (z₂ : 𝓞 K)) → γ w z₁ = γ w z₂)
    (w z : coprimeSubmonoid K M) :
    evalKernelMod γ w
      (Ideal.Quotient.mk
        (Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) (z : 𝓞 K)) =
      γ w z := by
  set I := Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}
  set ξ := Ideal.Quotient.mk I (z : 𝓞 K)
  have hξ_mem : ξ ∈ coprimeModulusFinset M w := by
    rw [mem_coprimeModulusFinset_iff]; refine ⟨hM, ?_⟩; rw [Ideal.Quotient.factor_mk]
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {(z : 𝓞 K)} ⊔ Ideal.span {(M : 𝓞 K)} := by
      rw [Ideal.isCoprime_iff_sup_eq.mp z.2.2]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    have hm1 : Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (a * (z : 𝓞 K)) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-b, by linear_combination huv⟩
    rw [map_mul] at hm1
    exact ⟨⟨Ideal.Quotient.mk _ (z : 𝓞 K), Ideal.Quotient.mk _ a, by rw [mul_comm, hm1], hm1⟩, rfl⟩
  rw [evalKernelMod_of_mem γ w hξ_mem]
  have hsub : repOfCoprimeQuotient M w ξ - (z : 𝓞 K) ∈ I := by
    rw [← Ideal.Quotient.eq, mk_repOfCoprimeQuotient]
  obtain ⟨hdvdN, hdvdM⟩ := (dvd_mul_absNorm_iff w _).mp (Ideal.mem_span_singleton.mp hsub)
  exact hper w ⟨repOfCoprimeQuotient M w ξ, repOfCoprimeQuotient_mem_coprimeSubmonoid hξ_mem⟩ z
    hdvdN hdvdM

/-- Koymans–Rome $\ell$-th power-residue kernel axioms over $\mathcal{O}_K$. -/
structure IsPowerResidueKernel (l M : ℕ) (C₁ C₂ : ℝ)
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (A_bad : Set ℕ) : Prop where
  /-- Every kernel value is either $0$ or an $\ell$-th root of unity in $\mathbb{C}$. -/
  values_in_roots : ∀ w z, γ w z = 0 ∨ (γ w z) ^ l = 1
  /-- Complete multiplicativity in the right variable. -/
  mul_right : ∀ w z₁ z₂, γ w (z₁ * z₂) = γ w z₁ * γ w z₂
  /-- Complete multiplicativity in the left variable. -/
  mul_left : ∀ w₁ w₂ z, γ (w₁ * w₂) z = γ w₁ z * γ w₂ z
  /-- Periodicity in the right variable modulo $N(\langle w \rangle)$ and $M$. -/
  periodic_right : ∀ w z₁ z₂ : coprimeSubmonoid K M,
    ((Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : 𝓞 K) ∣ (z₁ : 𝓞 K) - (z₂ : 𝓞 K)) →
    ((M : 𝓞 K) ∣ (z₁ : 𝓞 K) - (z₂ : 𝓞 K)) → γ w z₁ = γ w z₂
  /-- Character-sum cancellation modulo $M \cdot N(\langle w \rangle)$ outside
  $A_{\mathrm{bad}}$. -/
  sum_coprime_eq_zero : ∀ w : coprimeSubmonoid K M,
    Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) ∉ A_bad →
      ∑ ξ ∈ coprimeModulusFinset M w, evalKernelMod γ w ξ = 0
  /-- Power-saving sparsity $\#(A_{\mathrm{bad}} \cap [1, X]) \le C_1 X^{1 - C_2}$. -/
  bad_count_le : ∀ X : ℝ, 1 ≤ X → ((A_bad ∩ Set.Icc 1 ⌊X⌋₊).ncard : ℝ) ≤ C₁ * X ^ (1 - C₂)

/-- Every value of `IsPowerResidueKernel` (for $\ell \ge 1$) has complex norm at most $1$. -/
theorem IsPowerResidueKernel.norm_le_one {l M : ℕ} {C₁ C₂ : ℝ}
    {γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ} {A_bad : Set ℕ}
    (hγ : IsPowerResidueKernel l M C₁ C₂ γ A_bad) (hl : 1 ≤ l)
    (w z : coprimeSubmonoid K M) : ‖γ w z‖ ≤ 1 := by
  rcases hγ.values_in_roots w z with h0 | hpow
  · simp [h0]
  · exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hl)).mp
      (by rw [← norm_pow, hpow, norm_one])).le

private lemma finite_coprimeTranslateSet (b : FreeUnitBasis K) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t : NumberField.Units.torsion K) :
    ({w : coprimeSubmonoid K M | (w : 𝓞 K) ∈ normBoundedTranslateFinset b t X ∧
      Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (w : 𝓞 K) = δ}).Finite :=
  Set.Finite.of_finite_image ((normBoundedTranslateFinset b t X).finite_toSet.subset
    fun _ ⟨_, ⟨hw, _⟩, hval⟩ ↦ hval ▸ hw) Subtype.val_injective.injOn

/-- Finite index set of coprime $w \in t \cdot \mathcal{F}$ of norm at most $X$ with
$w \equiv \delta \pmod{\langle M \rangle}$. -/
noncomputable def coprimeTranslateFinset (b : FreeUnitBasis K) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t : NumberField.Units.torsion K) :
    Finset (coprimeSubmonoid K M) :=
  (finite_coprimeTranslateSet b M X δ t).toFinset

@[simp, grind =]
theorem mem_coprimeTranslateFinset_iff {b : FreeUnitBasis K} {M : ℕ} {X : ℝ}
    {δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ} {t : NumberField.Units.torsion K}
    {w : coprimeSubmonoid K M} :
    w ∈ coprimeTranslateFinset b M X δ t ↔ (w : 𝓞 K) ∈ normBoundedTranslateFinset b t X ∧
      Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (w : 𝓞 K) = δ := by
  change w ∈ (finite_coprimeTranslateSet b M X δ t).toFinset ↔ _; exact Set.Finite.mem_toFinset _

/-- Bilinear sum $\sum_w \sum_z \alpha_w \beta_z \gamma(w, z)$ over norm-bounded fundamental-domain
translates in fixed coprime residue classes modulo $M$. -/
noncomputable def bilinearKernelSum (b : FreeUnitBasis K) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t₁ t₂ : NumberField.Units.torsion K)
    (α β : 𝓞 K → ℂ) (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) : ℂ :=
  ∑ w ∈ coprimeTranslateFinset b M X δ t₁,
    ∑ z ∈ coprimeTranslateFinset b M Y ε t₂, α (w : 𝓞 K) * β (z : 𝓞 K) * γ w z

/-- Definitional formula for `PaperLib.LargeSieve.bilinearKernelSum`. -/
theorem bilinearKernelSum_def (b : FreeUnitBasis K) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t₁ t₂ : NumberField.Units.torsion K)
    (α β : 𝓞 K → ℂ) (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) :
    bilinearKernelSum b M X Y δ ε t₁ t₂ α β γ =
      ∑ w ∈ coprimeTranslateFinset b M X δ t₁,
        ∑ z ∈ coprimeTranslateFinset b M Y ε t₂, α (w : 𝓞 K) * β (z : 𝓞 K) * γ w z := by rfl

@[simp, grind =]
theorem bilinearKernelSum_zero_left (b : FreeUnitBasis K) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t₁ t₂ : NumberField.Units.torsion K)
    (β : 𝓞 K → ℂ) (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) :
    bilinearKernelSum b M X Y δ ε t₁ t₂ 0 β γ = 0 := by simp [bilinearKernelSum_def]

@[simp, grind =]
theorem bilinearKernelSum_zero_right (b : FreeUnitBasis K) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t₁ t₂ : NumberField.Units.torsion K)
    (α : 𝓞 K → ℂ) (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) :
    bilinearKernelSum b M X Y δ ε t₁ t₂ α 0 γ = 0 := by simp [bilinearKernelSum_def]

private lemma finite_coprimeRankZeroSet (hr : NumberField.Units.rank K = 0) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) :
    ({w : coprimeSubmonoid K M | (Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℝ) ≤ X ∧
      Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (w : 𝓞 K) = δ}).Finite := by
  refine (coprimeTranslateFinset (FreeUnitBasis.canonical K) M X δ 1).finite_toSet.subset ?_
  rintro w ⟨hle, hδ⟩
  rw [Finset.mem_coe, mem_coprimeTranslateFinset_iff,
    mem_normBoundedTranslateFinset_iff_of_rank_zero _ _ hr]
  exact ⟨⟨w.2.1, hle⟩, hδ⟩

/-- Basis-free finite index set of coprime $w \in \mathcal{O}_K \setminus \{0\}$ with
$N(\langle w \rangle) \le X$ and $w \equiv \delta \pmod{\langle M \rangle}$ when
$\mathrm{rank}(\mathcal{O}_K^\times) = 0$. -/
noncomputable def coprimeRankZeroFinset (hr : NumberField.Units.rank K = 0) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) : Finset (coprimeSubmonoid K M) :=
  (finite_coprimeRankZeroSet hr M X δ).toFinset

@[simp, grind =]
theorem mem_coprimeRankZeroFinset_iff (hr : NumberField.Units.rank K = 0) {M : ℕ} {X : ℝ}
    {δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ} {w : coprimeSubmonoid K M} :
    w ∈ coprimeRankZeroFinset hr M X δ ↔ (Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℝ) ≤ X ∧
      Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (w : 𝓞 K) = δ := by
  change w ∈ (finite_coprimeRankZeroSet hr M X δ).toFinset ↔ _; exact Set.Finite.mem_toFinset _

/-- Over a unit-rank-zero number field, `coprimeTranslateFinset` equals `coprimeRankZeroFinset`. -/
theorem coprimeTranslateFinset_eq_of_rank_zero (b : FreeUnitBasis K)
    (t : NumberField.Units.torsion K) (hr : NumberField.Units.rank K = 0) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) :
    coprimeTranslateFinset b M X δ t = coprimeRankZeroFinset hr M X δ := by
  ext w; rw [mem_coprimeTranslateFinset_iff, mem_normBoundedTranslateFinset_iff_of_rank_zero b t hr,
    mem_coprimeRankZeroFinset_iff hr]
  exact ⟨fun ⟨⟨_, hle⟩, hδ⟩ ↦ ⟨hle, hδ⟩, fun ⟨hle, hδ⟩ ↦ ⟨⟨w.2.1, hle⟩, hδ⟩⟩

/-- Basis-free bilinear power-residue kernel sum over a number field of unit rank zero. -/
noncomputable def bilinearKernelSumRankZero (hr : NumberField.Units.rank K = 0) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (α β : 𝓞 K → ℂ)
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) : ℂ :=
  ∑ w ∈ coprimeRankZeroFinset hr M X δ,
    ∑ z ∈ coprimeRankZeroFinset hr M Y ε, α (w : 𝓞 K) * β (z : 𝓞 K) * γ w z

/-- Definitional formula for `PaperLib.LargeSieve.bilinearKernelSumRankZero`. -/
theorem bilinearKernelSumRankZero_def (hr : NumberField.Units.rank K = 0) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (α β : 𝓞 K → ℂ)
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) :
    bilinearKernelSumRankZero hr M X Y δ ε α β γ =
      ∑ w ∈ coprimeRankZeroFinset hr M X δ,
        ∑ z ∈ coprimeRankZeroFinset hr M Y ε, α (w : 𝓞 K) * β (z : 𝓞 K) * γ w z := by rfl

/-- Over a unit-rank-zero number field, `bilinearKernelSum` equals `bilinearKernelSumRankZero`. -/
theorem bilinearKernelSum_eq_of_rank_zero (b : FreeUnitBasis K)
    (hr : NumberField.Units.rank K = 0) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (t₁ t₂ : NumberField.Units.torsion K)
    (α β : 𝓞 K → ℂ) (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) :
    bilinearKernelSum b M X Y δ ε t₁ t₂ α β γ =
      bilinearKernelSumRankZero hr M X Y δ ε α β γ := by
  rw [bilinearKernelSum_def, bilinearKernelSumRankZero_def,
    coprimeTranslateFinset_eq_of_rank_zero b t₁ hr, coprimeTranslateFinset_eq_of_rank_zero b t₂ hr]

end KernelAndBilinearSum

/-- **Koymans–Rome bilinear large sieve for $\ell$-th power-residue kernels**: for any number field
$K$, torsion-free unit basis $b$ of $K$, and rational prime $\ell$, there exists $C_K > 0$ such
that for every modulus $M \ge 1$ and constants $C_1 > 0$, $0 < C_2 < 1$, an implied constant
$C_{\mathrm{imp}} > 0$ bounds every bilinear sum with $\|\alpha\|_\infty, \|\beta\|_\infty \le 1$,
$2 \le X \le Y$, and $(\gamma, A_{\mathrm{bad}})$ satisfying `IsPowerResidueKernel`. -/
megatheorem koymans_rome_bilinear_large_sieve {K : Type u} [Field K] [NumberField K]
    (b : FreeUnitBasis K) (l : ℕ) [Fact l.Prime] :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ {C₁ C₂ : ℝ}, 0 < C₁ → 0 < C₂ → C₂ < 1 →
        ∃ C_imp : ℝ, 0 < C_imp ∧
          ∀ (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (A_bad : Set ℕ),
            IsPowerResidueKernel l M C₁ C₂ γ A_bad →
            ∀ {X Y : ℝ}, 2 ≤ X → X ≤ Y →
            ∀ (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ)
              (t₁ t₂ : NumberField.Units.torsion K) (α β : 𝓞 K → ℂ),
              (∀ w, ‖α w‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) →
                ‖bilinearKernelSum b M X Y δ ε t₁ t₂ α β γ‖ ≤
                  C_imp * (X ^ (-C₂ / (3 * (Module.finrank ℚ K : ℝ))) +
                    Y ^ (-(1 / (6 * (Module.finrank ℚ K : ℝ))))) *
                    X * Y * (Real.log (X * Y)) ^ C_K

/-- Basis-free specialization of `PaperLib.LargeSieve.koymans_rome_bilinear_large_sieve` to number
fields of unit rank zero. -/
@[megatheorem_corollary]
theorem koymans_rome_bilinear_large_sieve_rank_zero {K : Type u} [Field K] [NumberField K]
    (hr : NumberField.Units.rank K = 0) (l : ℕ) [Fact l.Prime] :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ {C₁ C₂ : ℝ}, 0 < C₁ → 0 < C₂ → C₂ < 1 →
        ∃ C_imp : ℝ, 0 < C_imp ∧
          ∀ (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (A_bad : Set ℕ),
            IsPowerResidueKernel l M C₁ C₂ γ A_bad →
            ∀ {X Y : ℝ}, 2 ≤ X → X ≤ Y →
            ∀ (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (α β : 𝓞 K → ℂ),
              (∀ w, ‖α w‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) →
                ‖bilinearKernelSumRankZero hr M X Y δ ε α β γ‖ ≤
                  C_imp * (X ^ (-C₂ / (3 * (Module.finrank ℚ K : ℝ))) +
                    Y ^ (-(1 / (6 * (Module.finrank ℚ K : ℝ))))) *
                    X * Y * (Real.log (X * Y)) ^ C_K := by
  obtain ⟨C_K, hCK, hmain⟩ := koymans_rome_bilinear_large_sieve (FreeUnitBasis.canonical K) l
  refine ⟨C_K, hCK, fun M hM {C₁ C₂} hC₁ hC₂0 hC₂1 ↦ ?_⟩
  obtain ⟨C_imp, hCimp, hbound⟩ := hmain M hM hC₁ hC₂0 hC₂1
  refine ⟨C_imp, hCimp, fun γ A_bad hγ {X Y} hX hXY δ ε α β hα hβ ↦ ?_⟩
  rw [← bilinearKernelSum_eq_of_rank_zero (FreeUnitBasis.canonical K) hr M X Y δ ε 1 1 α β γ]
  exact hbound γ A_bad hγ hX hXY δ ε 1 1 α β hα hβ

section RationalWitnesses

/-- The unit rank of $\mathbb{Q}$ is $0$. -/
theorem units_rank_rat : NumberField.Units.rank ℚ = 0 := by classical simp [NumberField.Units.rank]

private lemma absNorm_span_rat (x : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {x}) = (Rat.ringOfIntegersEquiv x).natAbs := by
  let e := Rat.ringOfIntegersEquiv
  have hmap : Ideal.map (e : 𝓞 ℚ →+* ℤ) (Ideal.span {x}) = Ideal.span {e x} := by
    simp [Ideal.map_span]
  have heq := Ideal.quotientEquiv (Ideal.span {x}) (Ideal.span {e x}) e hmap.symm
  rw [Ideal.absNorm_eq_natCard, Nat.card_congr heq.toEquiv, ← Ideal.absNorm_eq_natCard,
    Ideal.absNorm_span_singleton, Algebra.norm_self]; rfl

private lemma mk_span_nat_rat_eq_iff (M : ℕ) (x y : 𝓞 ℚ) :
    Ideal.Quotient.mk (Ideal.span {((M : ℕ) : 𝓞 ℚ)}) x =
      Ideal.Quotient.mk (Ideal.span {((M : ℕ) : 𝓞 ℚ)}) y ↔
        ((M : ℤ) ∣ Rat.ringOfIntegersEquiv x - Rat.ringOfIntegersEquiv y) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Rat.ringOfIntegersEquiv c, by
    simpa [map_sub, map_mul, map_natCast] using congrArg Rat.ringOfIntegersEquiv hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨Rat.ringOfIntegersEquiv.symm c, Rat.ringOfIntegersEquiv.injective
      (by simpa [map_sub, map_mul, map_natCast] using hc)⟩⟩

private lemma mk_span_nat_rat_eq_one_iff (M : ℕ) (x : 𝓞 ℚ) :
    Ideal.Quotient.mk (Ideal.span {((M : ℕ) : 𝓞 ℚ)}) x = 1 ↔
      ((M : ℤ) ∣ Rat.ringOfIntegersEquiv x - 1) := by
  rw [← map_one (Ideal.Quotient.mk _), mk_span_nat_rat_eq_iff, map_one]

private lemma unit_mod_two_rat_eq_one (ε : (𝓞 ℚ ⧸ Ideal.span {((2 : ℕ) : 𝓞 ℚ)})ˣ) :
    (ε : 𝓞 ℚ ⧸ Ideal.span {((2 : ℕ) : 𝓞 ℚ)}) = 1 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {((2 : ℕ) : 𝓞 ℚ)}) (ε : _)
  rcases (by omega : Rat.ringOfIntegersEquiv r % 2 = 0 ∨ Rat.ringOfIntegersEquiv r % 2 = 1) with
    h0 | h1
  · have hr0 : Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : 𝓞 ℚ)}) r = 0 := by
      rw [← map_zero (Ideal.Quotient.mk _), mk_span_nat_rat_eq_iff, map_zero]; omega
    have h10 : (1 : 𝓞 ℚ ⧸ Ideal.span {((2 : ℕ) : 𝓞 ℚ)}) = 0 := by
      rw [← Units.inv_mul ε, ← hr, hr0, mul_zero]
    have hdvd := (mk_span_nat_rat_eq_one_iff 2 0).mp (by simpa using h10.symm)
    simp at hdvd
  · rw [← hr, mk_span_nat_rat_eq_one_iff]; omega

private lemma odd_symm_mem_coprimeSubmonoid_two {m : ℤ} (hm : m % 2 = 1) :
    Rat.ringOfIntegersEquiv.symm m ∈ coprimeSubmonoid ℚ 2 := by
  refine mem_coprimeSubmonoid_of_mk_eq_unit (fun h0 ↦ ?_) 1 ?_
  · have : m = 0 := by simpa using congrArg Rat.ringOfIntegersEquiv h0
    omega
  · rw [Units.val_one, mk_span_nat_rat_eq_one_iff, RingEquiv.apply_symm_apply]; omega

private lemma norm_sum_range_periodic_le {q : ℕ} (hq : 1 ≤ q) {F : ℤ → ℂ}
    (hnorm : ∀ m : ℤ, ‖F m‖ ≤ 1) (hper : ∀ m : ℤ, F (m + q) = F m)
    (h0 : ∑ k ∈ Finset.range q, F k = 0) (L : ℕ) :
    ∀ a : ℤ, ‖∑ k ∈ Finset.range L, F (a + k)‖ ≤ q := by
  have hzero : ∀ a : ℤ, ∑ k ∈ Finset.range q, F (a + k) = 0 := by
    have hstep : ∀ b : ℤ, ∑ k ∈ Finset.range q, F (b + 1 + k) =
        ∑ k ∈ Finset.range q, F (b + k) := fun b ↦ by
      have h1 := Finset.sum_range_succ (fun k ↦ F (b + k)) q
      have h2 := Finset.sum_range_succ' (fun k ↦ F (b + k)) q
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h1 h2
      have h3 : ∑ k ∈ Finset.range q, F (b + (k + 1)) + F b =
          ∑ k ∈ Finset.range q, F (b + k) + F (b + q) := by linear_combination h2.symm.trans h1
      rw [hper b] at h3
      have h4 : ∑ k ∈ Finset.range q, F (b + (k + 1)) = ∑ k ∈ Finset.range q, F (b + k) := by
        linear_combination h3
      exact (Finset.sum_congr rfl fun k _ ↦ by ring_nf).trans h4
    intro a; induction a using Int.induction_on with
    | zero => simpa using h0
    | succ k ih => rw [hstep k, ih]
    | pred k ih => rw [← hstep (-↑k - 1)]; convert ih using 2; ring_nf
  refine Nat.strong_induction_on L fun m ih a ↦ ?_
  by_cases hmq : m < q
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hnorm _).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_le]
    exact hmq.le
  · push Not at hmq
    rw [(Nat.add_sub_of_le hmq).symm, Finset.sum_range_add, hzero a, zero_add,
      show ∑ x ∈ Finset.range (m - q), F (a + ↑(q + x)) =
        ∑ x ∈ Finset.range (m - q), F ((a + q) + x) from
          Finset.sum_congr rfl fun x _ ↦ by push_cast; ring_nf]
    exact ih (m - q) (by omega) (a + q)

private lemma norm_sum_good_mod_two_le {C₁ C₂ : ℝ}
    {γ : coprimeSubmonoid ℚ 2 → coprimeSubmonoid ℚ 2 → ℂ} {A_bad : Set ℕ}
    (hγ : IsPowerResidueKernel 2 2 C₁ C₂ γ A_bad) (b : FreeUnitBasis ℚ)
    (ε : (𝓞 ℚ ⧸ Ideal.span {(2 : 𝓞 ℚ)})ˣ) (t₂ : NumberField.Units.torsion ℚ) {Y : ℝ} (hY : 0 ≤ Y)
    (w : coprimeSubmonoid ℚ 2) (hw_good : Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)}) ∉ A_bad) :
    ‖∑ z ∈ coprimeTranslateFinset b 2 Y ε t₂, γ w z‖ ≤
      2 * (Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)}) : ℝ) := by
  classical
  set n := Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)})
  have hn_pos : 1 ≤ n := pos_absNorm_of_mem_coprimeSubmonoid w
  set q := 2 * n
  let F : ℤ → ℂ := fun m ↦
    if hm : m % 2 = 1 then
      γ w ⟨Rat.ringOfIntegersEquiv.symm m, odd_symm_mem_coprimeSubmonoid_two hm⟩
    else 0
  have hF_norm : ∀ m : ℤ, ‖F m‖ ≤ 1 := fun m ↦ by
    dsimp [F]; split_ifs; exacts [hγ.norm_le_one (by decide) w _, by simp]
  have hF_per : ∀ m : ℤ, F (m + q) = F m := fun m ↦ by
    have hmod : (m + (q : ℤ)) % 2 = m % 2 := by
      have : (q : ℤ) = 2 * (n : ℤ) := by push_cast [q]; ring
      omega
    dsimp [F]; split_ifs with hmq hm hm'
    · refine hγ.periodic_right w _ _
        ⟨Rat.ringOfIntegersEquiv.symm 2, Rat.ringOfIntegersEquiv.injective ?_⟩
        ⟨Rat.ringOfIntegersEquiv.symm (n : ℤ), Rat.ringOfIntegersEquiv.injective ?_⟩
      · simp only [q, Nat.cast_mul, map_sub, map_mul, map_natCast, map_ofNat,
          RingEquiv.apply_symm_apply]; ring
      · simp only [q, Nat.cast_mul, map_sub, map_mul, map_natCast, RingEquiv.apply_symm_apply]
        ring
    · exact (hm (hmod.symm.trans hmq)).elim
    · exact (hmq (hmod.trans hm')).elim
    · rfl
  have hF_block : ∑ k ∈ Finset.range q, F k = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun k : ℕ ↦ (k : ℤ) % 2 = 1)]
    have heven : ∑ k ∈ (Finset.range q).filter (fun k : ℕ ↦ ¬(k : ℤ) % 2 = 1), F k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        dite_eq_right_iff.mpr fun hm ↦ ((Finset.mem_filter.mp hk).2 hm).elim
    rw [heven, add_zero]
    set Iq := Ideal.span {((2 * n : ℕ) : 𝓞 ℚ)}
    have hbij : ∑ k ∈ (Finset.range q).filter (fun k : ℕ ↦ (k : ℤ) % 2 = 1), F k =
        ∑ ξ ∈ coprimeModulusFinset 2 w, evalKernelMod γ w ξ := by
      refine Finset.sum_bij (fun k _ ↦ Ideal.Quotient.mk Iq (Rat.ringOfIntegersEquiv.symm k))
        (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun ξ hξ ↦ ?_) (fun k hk ↦ ?_)
      · rw [mem_coprimeModulusFinset_iff]; refine ⟨by decide, ?_⟩
        rw [Ideal.Quotient.factor_mk]
        have h1 : Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : 𝓞 ℚ)})
            (Rat.ringOfIntegersEquiv.symm (k : ℤ)) = 1 := by
          rw [mk_span_nat_rat_eq_one_iff, RingEquiv.apply_symm_apply]
          have := (Finset.mem_filter.mp hk).2; omega
        exact h1 ▸ isUnit_one
      · have hk₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
        have hk₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
        obtain ⟨c, hc⟩ := (mk_span_nat_rat_eq_iff q _ _).mp heq
        simp only [RingEquiv.apply_symm_apply] at hc
        have hc0 : c = 0 := by nlinarith
        exact Nat.cast_injective (by rw [hc0, mul_zero] at hc; linarith : (k₁ : ℤ) = k₂)
      · obtain ⟨_, u, hu⟩ := mem_coprimeModulusFinset_iff.mp hξ
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective ξ
        have hqZ : (0 : ℤ) < q := by positivity
        let k : ℕ := (Rat.ringOfIntegersEquiv x % (q : ℤ)).toNat
        have hk_cast : (k : ℤ) = Rat.ringOfIntegersEquiv x % (q : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
        have hlt := Int.emod_lt_of_pos (Rat.ringOfIntegersEquiv x) hqZ
        have hmk : Ideal.Quotient.mk Iq (Rat.ringOfIntegersEquiv.symm (k : ℤ)) =
            Ideal.Quotient.mk Iq x := by
          rw [mk_span_nat_rat_eq_iff, RingEquiv.apply_symm_apply, hk_cast]
          exact ⟨-(Rat.ringOfIntegersEquiv x / (q : ℤ)),
            by linarith [Int.emod_add_mul_ediv (Rat.ringOfIntegersEquiv x) (q : ℤ)]⟩
        have hodd : (k : ℤ) % 2 = 1 := by
          rw [← hmk, Ideal.Quotient.factor_mk] at hu
          have hu1 := hu.symm.trans (unit_mod_two_rat_eq_one u)
          rw [mk_span_nat_rat_eq_one_iff, RingEquiv.apply_symm_apply] at hu1; omega
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd⟩, hmk⟩
      · dsimp [F]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp hk).2)]
        exact (evalKernelMod_mk (by decide) hγ.periodic_right w _).symm
    rw [hbij, hγ.sum_coprime_eq_zero w hw_good]
  have hsum_z : ∑ z ∈ coprimeTranslateFinset b 2 Y ε t₂, γ w z =
      ∑ k ∈ Finset.range (2 * ⌊Y⌋₊ + 1), F (-(⌊Y⌋₊ : ℤ) + k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * ⌊Y⌋₊ + 1))
      (fun k : ℕ ↦ (-(⌊Y⌋₊ : ℤ) + k) % 2 = 1)]
    have heven : ∑ k ∈ (Finset.range (2 * ⌊Y⌋₊ + 1)).filter
        (fun k : ℕ ↦ ¬(-(⌊Y⌋₊ : ℤ) + k) % 2 = 1), F (-(⌊Y⌋₊ : ℤ) + k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        dite_eq_right_iff.mpr fun hm ↦ ((Finset.mem_filter.mp hk).2 hm).elim
    rw [heven, add_zero]
    symm; refine Finset.sum_bij
      (fun k hk ↦ ⟨Rat.ringOfIntegersEquiv.symm (-(⌊Y⌋₊ : ℤ) + k),
        odd_symm_mem_coprimeSubmonoid_two (Finset.mem_filter.mp hk).2⟩)
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun z hz ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨hk_lt, hodd⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hk_lt
      rw [mem_coprimeTranslateFinset_iff,
        mem_normBoundedTranslateFinset_iff_of_rank_zero b t₂ units_rank_rat]
      refine ⟨⟨(odd_symm_mem_coprimeSubmonoid_two hodd).1, ?_⟩, ?_⟩
      · rw [absNorm_span_rat, RingEquiv.apply_symm_apply]
        exact (Nat.cast_le.mpr (by omega)).trans (Nat.floor_le hY)
      · rw [unit_mod_two_rat_eq_one ε, mk_span_nat_rat_eq_one_iff]
        dsimp only; rw [RingEquiv.apply_symm_apply]; omega
    · have := congrArg (fun z : coprimeSubmonoid ℚ 2 ↦ Rat.ringOfIntegersEquiv (z : 𝓞 ℚ)) heq
      simp only [RingEquiv.apply_symm_apply] at this; omega
    · rw [mem_coprimeTranslateFinset_iff,
        mem_normBoundedTranslateFinset_iff_of_rank_zero b t₂ units_rank_rat,
        absNorm_span_rat, unit_mod_two_rat_eq_one ε, mk_span_nat_rat_eq_one_iff] at hz
      have hle_fl := Nat.le_floor hz.1.2
      let m := Rat.ringOfIntegersEquiv (z : 𝓞 ℚ)
      let k : ℕ := (m + ⌊Y⌋₊).toNat
      have hk_cast : (k : ℤ) = m + ⌊Y⌋₊ := Int.toNat_of_nonneg (by omega)
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        Subtype.ext (Rat.ringOfIntegersEquiv.injective ?_)⟩
      dsimp only; rw [RingEquiv.apply_symm_apply]; omega
    · dsimp [F]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp hk).2)]
  rw [hsum_z]
  exact_mod_cast norm_sum_range_periodic_le (by omega) hF_norm hF_per hF_block _ _

private lemma card_coprimeTranslateFinset_rat_le (b : FreeUnitBasis ℚ) (M : ℕ) {X : ℝ}
    (hX : 0 ≤ X) (δ : (𝓞 ℚ ⧸ Ideal.span {(M : 𝓞 ℚ)})ˣ) (t : NumberField.Units.torsion ℚ) :
    ((coprimeTranslateFinset b M X δ t).card : ℝ) ≤ 2 * X := by
  classical
  have hinj : Set.InjOn (fun w : coprimeSubmonoid ℚ M ↦ Rat.ringOfIntegersEquiv (w : 𝓞 ℚ))
      (coprimeTranslateFinset b M X δ t) :=
    fun _ _ _ _ h ↦ Subtype.ext (Rat.ringOfIntegersEquiv.injective h)
  have hsub : (coprimeTranslateFinset b M X δ t).image
      (fun w : coprimeSubmonoid ℚ M ↦ Rat.ringOfIntegersEquiv (w : 𝓞 ℚ)) ⊆
      (Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).erase 0 := fun m hm ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    rw [mem_coprimeTranslateFinset_iff,
      mem_normBoundedTranslateFinset_iff_of_rank_zero b t units_rank_rat, absNorm_span_rat] at hw
    have hle := Nat.le_floor hw.1.2
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨(map_ne_zero_iff _ Rat.ringOfIntegersEquiv.injective).mpr w.2.1, by omega, by omega⟩
  have hcard : (coprimeTranslateFinset b M X δ t).card ≤ 2 * ⌊X⌋₊ := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]; omega)
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; linarith [Nat.floor_le hX])

private lemma card_prod_norm_fiber_rat_le (S : Finset (coprimeSubmonoid ℚ 2)) {n : ℕ}
    (hn : 1 ≤ n) :
    ((S ×ˢ S).filter (fun p ↦ Ideal.absNorm (Ideal.span {(p.1 * p.2 : 𝓞 ℚ)}) = n)).card ≤
      4 * n.divisors.card := by
  classical
  let f : coprimeSubmonoid ℚ 2 × coprimeSubmonoid ℚ 2 → ℕ × (Bool × Bool) := fun p ↦
    ((Rat.ringOfIntegersEquiv (p.1 : 𝓞 ℚ)).natAbs,
      (decide (0 ≤ Rat.ringOfIntegersEquiv (p.1 : 𝓞 ℚ)),
        decide (0 ≤ Rat.ringOfIntegersEquiv (p.2 : 𝓞 ℚ))))
  have hmaps : ∀ p ∈ (S ×ˢ S).filter (fun p ↦ Ideal.absNorm (Ideal.span {(p.1 * p.2 : 𝓞 ℚ)}) = n),
      f p ∈ n.divisors ×ˢ (Finset.univ : Finset (Bool × Bool)) := fun p hp ↦ by
    have hprod := (Finset.mem_filter.mp hp).2
    rw [absNorm_span_rat, map_mul, Int.natAbs_mul] at hprod
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, hprod.symm⟩, by omega⟩,
      Finset.mem_univ _⟩
  have hinj : Set.InjOn f
      ((S ×ˢ S).filter (fun p ↦ Ideal.absNorm (Ideal.span {(p.1 * p.2 : 𝓞 ℚ)}) = n)) := by
    intro p₁ hp₁ p₂ hp₂ hfp
    have hprod₁ := (Finset.mem_filter.mp hp₁).2
    have hprod₂ := (Finset.mem_filter.mp hp₂).2
    rw [absNorm_span_rat, map_mul, Int.natAbs_mul] at hprod₁ hprod₂
    simp only [f, Prod.mk.injEq, decide_eq_decide] at hfp
    obtain ⟨ha₁, hs₁, hs₂⟩ := hfp
    have ha₁_pos : 0 < (Rat.ringOfIntegersEquiv (p₁.1 : 𝓞 ℚ)).natAbs :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hprod₁; omega
    have ha₂ : (Rat.ringOfIntegersEquiv (p₁.2 : 𝓞 ℚ)).natAbs =
        (Rat.ringOfIntegersEquiv (p₂.2 : 𝓞 ℚ)).natAbs :=
      Nat.mul_left_cancel ha₁_pos (by rw [← hprod₂, ← ha₁] at hprod₁; exact hprod₁)
    exact Prod.ext (Subtype.ext (Rat.ringOfIntegersEquiv.injective (by omega)))
      (Subtype.ext (Rat.ringOfIntegersEquiv.injective (by omega)))
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
    (by simp [Finset.card_product, mul_comm])

private lemma sq_bilinearKernelSum_rat_two_le (b : FreeUnitBasis ℚ) {C₁ C₂ C_div : ℝ}
    (hC₁ : 0 < C₁) (hC₂0 : 0 < C₂) (hCdiv_pos : 0 < C_div)
    (hCdiv : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ (C₂ / 2))
    {γ : coprimeSubmonoid ℚ 2 → coprimeSubmonoid ℚ 2 → ℂ} {A_bad : Set ℕ}
    (hγ : IsPowerResidueKernel 2 2 C₁ C₂ γ A_bad) {X Y : ℝ} (hX : 2 ≤ X) (hY : 0 ≤ Y)
    (δ ε : (𝓞 ℚ ⧸ Ideal.span {(2 : 𝓞 ℚ)})ˣ) (t₁ t₂ : NumberField.Units.torsion ℚ)
    (α β : 𝓞 ℚ → ℂ) (hα : ∀ w, ‖α w‖ ≤ 1) (hβ : ∀ z, ‖β z‖ ≤ 1) :
    ‖bilinearKernelSum b 2 X Y δ ε t₁ t₂ α β γ‖ ^ 2 ≤
      16 * C₁ * C_div * X ^ (2 - C₂) * Y ^ 2 + 16 * X ^ 4 * Y := by
  classical
  have hX0 : 0 ≤ X := by linarith
  set SX := coprimeTranslateFinset b 2 X δ t₁
  set SY := coprimeTranslateFinset b 2 Y ε t₂
  have hcardX : (SX.card : ℝ) ≤ 2 * X := card_coprimeTranslateFinset_rat_le b 2 hX0 δ t₁
  have hcardY : (SY.card : ℝ) ≤ 2 * Y := card_coprimeTranslateFinset_rat_le b 2 hY ε t₂
  have hconj_mul : ∀ w₁ w₂ z, γ w₁ z * starRingEnd ℂ (γ w₂ z) = γ (w₁ * w₂) z := fun w₁ w₂ z ↦ by
    rw [hγ.mul_left]; congr 1
    rcases hγ.values_in_roots w₂ z with h0 | hsq
    · simp [h0]
    · rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · simp [h1]
      · simp [hm1]
  have hcs : ‖bilinearKernelSum b 2 X Y δ ε t₁ t₂ α β γ‖ ^ 2 ≤
      (SY.card : ℝ) * ∑ z ∈ SY, ‖∑ w ∈ SX, α (w : 𝓞 ℚ) * γ w z‖ ^ 2 := by
    have h1 : ‖bilinearKernelSum b 2 X Y δ ε t₁ t₂ α β γ‖ ≤
        ∑ z ∈ SY, (1 : ℝ) * ‖∑ w ∈ SX, α (w : 𝓞 ℚ) * γ w z‖ := by
      rw [bilinearKernelSum_def, Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      have hpull : ∑ w ∈ SX, α (w : 𝓞 ℚ) * β (z : 𝓞 ℚ) * γ w z =
          β (z : 𝓞 ℚ) * ∑ w ∈ SX, α (w : 𝓞 ℚ) * γ w z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, norm_mul, one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hβ _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq SY (fun _ ↦ (1 : ℝ))
      (fun z ↦ ‖∑ w ∈ SX, α (w : 𝓞 ℚ) * γ w z‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hexpand : ∑ z ∈ SY, ‖∑ w ∈ SX, α (w : 𝓞 ℚ) * γ w z‖ ^ 2 ≤
      ∑ p ∈ SX ×ˢ SX, ‖∑ z ∈ SY, γ (p.1 * p.2) z‖ := by
    have hC : (((∑ z ∈ SY, ‖∑ w ∈ SX, α (w : 𝓞 ℚ) * γ w z‖ ^ 2 : ℝ) : ℂ)) =
        ∑ p ∈ SX ×ˢ SX, α (p.1 : 𝓞 ℚ) * starRingEnd ℂ (α (p.2 : 𝓞 ℚ)) *
          ∑ z ∈ SY, γ (p.1 * p.2) z := by
      simp_rw [← Complex.normSq_eq_norm_sq]
      push_cast
      simp_rw [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      exact Finset.sum_congr rfl fun z _ ↦ by rw [map_mul, ← hconj_mul]; ring
    have hnorm := congrArg norm hC
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hnorm; rw [hnorm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by nlinarith [hα (p.1 : 𝓞 ℚ), hα (p.2 : 𝓞 ℚ), norm_nonneg (α (p.1 : 𝓞 ℚ)),
        norm_nonneg (α (p.2 : 𝓞 ℚ))])
  let pNorm (p : coprimeSubmonoid ℚ 2 × coprimeSubmonoid ℚ 2) : ℕ :=
    Ideal.absNorm (Ideal.span {((p.1 * p.2 : coprimeSubmonoid ℚ 2) : 𝓞 ℚ)})
  have hp_le : ∀ p ∈ SX ×ˢ SX, (pNorm p : ℝ) ≤ X ^ 2 := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [mem_coprimeTranslateFinset_iff,
      mem_normBoundedTranslateFinset_iff_of_rank_zero b t₁ units_rank_rat, absNorm_span_rat]
      at hp1 hp2
    dsimp [pNorm]; rw [absNorm_span_rat, map_mul, Int.natAbs_mul, Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Rat.ringOfIntegersEquiv (p.1 : 𝓞 ℚ)).natAbs,
      Nat.cast_nonneg (α := ℝ) (Rat.ringOfIntegersEquiv (p.2 : 𝓞 ℚ)).natAbs, hp1.1.2, hp2.1.2]
  rw [← Finset.sum_filter_add_sum_filter_not (SX ×ˢ SX) (fun p ↦ pNorm p ∈ A_bad)] at hexpand
  have hgood : ∑ p ∈ (SX ×ˢ SX).filter (fun p ↦ pNorm p ∉ A_bad),
      ‖∑ z ∈ SY, γ (p.1 * p.2) z‖ ≤ 8 * X ^ 4 := by
    have hterm : ∀ p ∈ (SX ×ˢ SX).filter (fun p ↦ pNorm p ∉ A_bad),
        ‖∑ z ∈ SY, γ (p.1 * p.2) z‖ ≤ 2 * X ^ 2 := fun p hp ↦ by
      obtain ⟨hp_mem, hp_good⟩ := Finset.mem_filter.mp hp
      exact (norm_sum_good_mod_two_le hγ b ε t₂ hY (p.1 * p.2) hp_good).trans
        (by linarith [hp_le p hp_mem])
    have hc : (((SX ×ˢ SX).filter (fun p ↦ pNorm p ∉ A_bad)).card : ℝ) ≤ (2 * X) ^ 2 := by
      have h1 : (((SX ×ˢ SX).filter (fun p ↦ pNorm p ∉ A_bad)).card : ℝ) ≤
          ((SX ×ˢ SX).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      rw [Finset.card_product, Nat.cast_mul] at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) SX.card]
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; nlinarith
  have hbad : ∑ p ∈ (SX ×ˢ SX).filter (fun p ↦ pNorm p ∈ A_bad),
      ‖∑ z ∈ SY, γ (p.1 * p.2) z‖ ≤ 8 * C₁ * C_div * X ^ (2 - C₂) * Y := by
    let Bbad := (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ n ∈ A_bad)
    have hmaps : ∀ p ∈ (SX ×ˢ SX).filter (fun p ↦ pNorm p ∈ A_bad), pNorm p ∈ Bbad := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos_absNorm_of_mem_coprimeSubmonoid (p.1 * p.2),
        Nat.le_floor (hp_le p (Finset.mem_filter.mp hp).1)⟩, (Finset.mem_filter.mp hp).2⟩
    have hcard_bad : (((SX ×ˢ SX).filter (fun p ↦ pNorm p ∈ A_bad)).card : ℝ) ≤
        4 * C₁ * C_div * X ^ (2 - C₂) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
      have hfib : ∀ n ∈ Bbad, ((((SX ×ˢ SX).filter (fun p ↦ pNorm p ∈ A_bad)).filter
          (fun p ↦ pNorm p = n)).card : ℝ) ≤ 4 * C_div * (X ^ 2) ^ (C₂ / 2) := fun n hn ↦ by
        obtain ⟨hn1, hnX2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hsub : (((SX ×ˢ SX).filter (fun p ↦ pNorm p ∈ A_bad)).filter
            (fun p ↦ pNorm p = n)).card ≤ 4 * n.divisors.card :=
          (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
              (Finset.mem_filter.mp hp).2⟩).trans
            (card_prod_norm_fiber_rat_le SX hn1)
        have hnR : (n : ℝ) ≤ X ^ 2 := (Nat.cast_le.mpr hnX2).trans (Nat.floor_le (by positivity))
        calc
          _ ≤ (4 : ℝ) * (n.divisors.card : ℝ) := by exact_mod_cast hsub
          _ ≤ 4 * (C_div * (n : ℝ) ^ (C₂ / 2)) := by gcongr; exact hCdiv n
          _ ≤ 4 * C_div * (X ^ 2) ^ (C₂ / 2) := by rw [mul_assoc]; gcongr
      have hBcard : (Bbad.card : ℝ) ≤ C₁ * (X ^ 2) ^ (1 - C₂) := by
        have hset : (Bbad : Set ℕ) = A_bad ∩ Set.Icc 1 ⌊X ^ 2⌋₊ := by
          ext n; simp [Bbad]; tauto
        rw [← Set.ncard_coe_finset, hset]; exact hγ.bad_count_le (X ^ 2) (by nlinarith)
      refine (Finset.sum_le_sum hfib).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        (Bbad.card : ℝ) * (4 * C_div * (X ^ 2) ^ (C₂ / 2)) ≤
            (C₁ * (X ^ 2) ^ (1 - C₂)) * (4 * C_div * (X ^ 2) ^ (C₂ / 2)) := by gcongr
        _ = 4 * C₁ * C_div * ((X ^ 2) ^ (1 - C₂) * (X ^ 2) ^ (C₂ / 2)) := by ring
        _ = 4 * C₁ * C_div * X ^ (2 - C₂) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast X 2, ← Real.rpow_mul hX0]
          congr 2; push_cast; ring
    have htriv : ∀ p ∈ (SX ×ˢ SX).filter (fun p ↦ pNorm p ∈ A_bad),
        ‖∑ z ∈ SY, γ (p.1 * p.2) z‖ ≤ 2 * Y := fun p _ ↦
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun z _ ↦
        hγ.norm_le_one (by decide) _ z).trans
          (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hcardY)
    refine (Finset.sum_le_sum htriv).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; nlinarith
  have hexp2 := hexpand.trans (add_le_add hbad hgood)
  have hmul := (mul_le_mul_of_nonneg_left hexp2 (Nat.cast_nonneg SY.card)).trans
    (mul_le_mul_of_nonneg_right hcardY (by positivity))
  linarith [hcs.trans hmul]

/-- **Unconditional small-$X$ Koymans–Rome large sieve over $\mathbb{Q}$**: for $\ell = 2$ and
$M = 2$, the Koymans–Rome bound holds under standard Lean axioms across $2 \le X$ and
$X^3 \le Y$. -/
theorem rat_bilinear_large_sieve_small_left (b : FreeUnitBasis ℚ) {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂0 : 0 < C₂) (_hC₂1 : C₂ < 1) :
    ∃ C_imp : ℝ, 0 < C_imp ∧
      ∀ (γ : coprimeSubmonoid ℚ 2 → coprimeSubmonoid ℚ 2 → ℂ) (A_bad : Set ℕ),
        IsPowerResidueKernel 2 2 C₁ C₂ γ A_bad →
        ∀ {X Y : ℝ}, 2 ≤ X → X ^ 3 ≤ Y →
        ∀ (δ ε : (𝓞 ℚ ⧸ Ideal.span {(2 : 𝓞 ℚ)})ˣ)
          (t₁ t₂ : NumberField.Units.torsion ℚ) (α β : 𝓞 ℚ → ℂ),
          (∀ w, ‖α w‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) →
            ‖bilinearKernelSum b 2 X Y δ ε t₁ t₂ α β γ‖ ≤
              C_imp * (X ^ (-C₂ / (3 * (Module.finrank ℚ ℚ : ℝ))) +
                Y ^ (-1 / (6 * (Module.finrank ℚ ℚ : ℝ)))) *
                X * Y * (Real.log (X * Y)) ^ (1 : ℝ) := by
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hC₂0)
  refine ⟨4 * Real.sqrt (C₁ * C_div + 1) / Real.log 4, by positivity,
    fun γ A_bad hγ {X Y} hX hX3Y δ ε t₁ t₂ α β hα hβ ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hY8 : 8 ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX 3]
  have hY0 : 0 ≤ Y := by linarith
  have hstep1 := sq_bilinearKernelSum_rat_two_le b hC₁ hC₂0 hCdiv_pos hCdiv hγ hX hY0 δ ε t₁ t₂
    α β hα hβ
  set A := X ^ (-C₂ / 3) * X * Y
  set B := Y ^ (-1 / 6 : ℝ) * X * Y
  have hterm1 : X ^ (2 - C₂) * Y ^ 2 ≤ A ^ 2 := by
    have hx_rhs : (X ^ (-C₂ / 3) * X) ^ 2 = X ^ (2 - 2 * C₂ / 3) := by
      rw [← Real.rpow_add_one (by linarith), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hX0]; ring_nf
    calc
      X ^ (2 - C₂) * Y ^ 2 ≤ X ^ (2 - 2 * C₂ / 3) * Y ^ 2 := by gcongr <;> linarith
      _ = A ^ 2 := by dsimp [A]; rw [← hx_rhs]; ring
  have hterm2 : X ^ 4 * Y ≤ B ^ 2 := by
    have hy_rhs : (Y ^ (-1 / 6 : ℝ) * Y) ^ 2 = Y ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_add_one (by linarith), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hY0]; norm_num
    have hx2y : X ^ 2 ≤ Y ^ (2 / 3 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hX3Y (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rwa [← Real.rpow_natCast X 3, ← Real.rpow_mul hX0,
        show (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hpow
    have hy53 : Y ^ (2 / 3 : ℝ) * Y = Y ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_add_one (by linarith)]; norm_num
    calc
      X ^ 4 * Y = X ^ 2 * (X ^ 2 * Y) := by ring
      _ ≤ X ^ 2 * (Y ^ (2 / 3 : ℝ) * Y) := by gcongr
      _ = B ^ 2 := by dsimp [B]; rw [hy53, ← hy_rhs]; ring
  have hsq : ‖bilinearKernelSum b 2 X Y δ ε t₁ t₂ α β γ‖ ^ 2 ≤
      (4 * Real.sqrt (C₁ * C_div + 1) * (A + B)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 16 * C₁ * C_div)
    have h2 := mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 16)
    have he1 : 0 ≤ 16 * C₁ * C_div * B ^ 2 := by positivity
    have he2 : 0 ≤ 16 * A ^ 2 := by positivity
    have he3 : 0 ≤ 32 * (C₁ * C_div + 1) * (A * B) := by positivity
    have hsq_eq : (4 * Real.sqrt (C₁ * C_div + 1) * (A + B)) ^ 2 =
        16 * (C₁ * C_div + 1) * (A + B) ^ 2 := by
      rw [show (4 * Real.sqrt (C₁ * C_div + 1) * (A + B)) ^ 2 =
        16 * (Real.sqrt (C₁ * C_div + 1)) ^ 2 * (A + B) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    rw [hsq_eq]
    linarith [show 16 * (C₁ * C_div + 1) * (A + B) ^ 2 =
      16 * C₁ * C_div * A ^ 2 + 16 * B ^ 2 + 16 * C₁ * C_div * B ^ 2 + 16 * A ^ 2 +
        32 * (C₁ * C_div + 1) * (A * B) by ring]
  have hnorm_le := (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hfinrank : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  rw [hfinrank, mul_one, mul_one, Real.rpow_one]
  have hlog4 : Real.log 4 ≤ Real.log (X * Y) := Real.log_le_log (by norm_num) (by nlinarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  calc
    ‖bilinearKernelSum b 2 X Y δ ε t₁ t₂ α β γ‖ ≤
        4 * Real.sqrt (C₁ * C_div + 1) * (A + B) := hnorm_le
    _ = (4 * Real.sqrt (C₁ * C_div + 1) / Real.log 4) * (A + B) * Real.log 4 := by
      field_simp [hlog4_pos.ne']
    _ ≤ (4 * Real.sqrt (C₁ * C_div + 1) / Real.log 4) * (A + B) * Real.log (X * Y) := by gcongr
    _ = (4 * Real.sqrt (C₁ * C_div + 1) / Real.log 4) *
        (X ^ (-C₂ / 3) + Y ^ (-1 / 6 : ℝ)) * X * Y * Real.log (X * Y) := by dsimp [A, B]; ring

private def chiFourInt (m : ℤ) : ℂ :=
  if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

private lemma chiFourInt_props :
    (∀ m₁ m₂ : ℤ, chiFourInt (m₁ * m₂) = chiFourInt m₁ * chiFourInt m₂) ∧
    (∀ m : ℤ, chiFourInt (-m) = -chiFourInt m) ∧
    (∀ m : ℤ, m % 2 = 1 → (chiFourInt m) ^ 2 = 1) := by
  refine ⟨fun m₁ m₂ ↦ ?_, fun m ↦ ?_, fun m hm ↦ ?_⟩
  · dsimp [chiFourInt]; rw [Int.mul_emod]
    have := Int.emod_nonneg m₁ (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos m₁ (by decide : (0 : ℤ) < 4)
    have := Int.emod_nonneg m₂ (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos m₂ (by decide : (0 : ℤ) < 4)
    interval_cases (m₁ % 4) <;> interval_cases (m₂ % 4) <;> norm_num
  · dsimp [chiFourInt]
    have := Int.emod_nonneg m (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 4)
    rw [show (-m) % 4 = (4 - m % 4) % 4 by omega]; interval_cases (m % 4) <;> norm_num
  · dsimp [chiFourInt]; rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with h | h <;> simp [h]

private lemma odd_of_mem_coprimeSubmonoid_four (z : coprimeSubmonoid ℚ 4) :
    Rat.ringOfIntegersEquiv (z : 𝓞 ℚ) % 2 = 1 := by
  have hcop := coprime_absNorm_of_mem_coprimeSubmonoid z
  rw [absNorm_span_rat] at hcop
  have := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by decide : 2 ∣ 4)))
  omega

/-- **Hypothesis-sharpness of `bad_count_le`**: over $K = \mathbb{Q}$ with $\ell = 2$ and $M = 4$,
there exist $\gamma$ and $A_{\mathrm{bad}} \subseteq \mathbb{N}$ satisfying root-of-unity values,
bimultiplicativity, periodicity, and coprime character-sum cancellation outside $A_{\mathrm{bad}}$,
yet violating the Koymans–Rome bound for every $C_K, C_{\mathrm{imp}} > 0$ and $0 < C_2 < 1$. -/
theorem exists_not_bilinear_bound_without_bad_count (b : FreeUnitBasis ℚ) :
    ∃ (γ : coprimeSubmonoid ℚ 4 → coprimeSubmonoid ℚ 4 → ℂ) (A_bad : Set ℕ),
      (∀ w z, γ w z = 0 ∨ (γ w z) ^ 2 = 1) ∧
      (∀ w z₁ z₂, γ w (z₁ * z₂) = γ w z₁ * γ w z₂) ∧
      (∀ w₁ w₂ z, γ (w₁ * w₂) z = γ w₁ z * γ w₂ z) ∧
      (∀ w z₁ z₂ : coprimeSubmonoid ℚ 4,
        ((Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)}) : 𝓞 ℚ) ∣ (z₁ : 𝓞 ℚ) - (z₂ : 𝓞 ℚ)) →
        ((4 : 𝓞 ℚ) ∣ (z₁ : 𝓞 ℚ) - (z₂ : 𝓞 ℚ)) → γ w z₁ = γ w z₂) ∧
      (∀ w : coprimeSubmonoid ℚ 4,
        Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)}) ∉ A_bad →
          ∑ ξ ∈ coprimeModulusFinset 4 w, evalKernelMod γ w ξ = 0) ∧
      ∀ {C_K C_imp C₂ : ℝ}, 0 < C_K → 0 < C_imp → 0 < C₂ → C₂ < 1 →
        ∃ (X Y : ℝ), 2 ≤ X ∧ X ≤ Y ∧
          ∃ (δ ε : (𝓞 ℚ ⧸ Ideal.span {(4 : 𝓞 ℚ)})ˣ)
            (t₁ t₂ : NumberField.Units.torsion ℚ) (α β : 𝓞 ℚ → ℂ),
            (∀ w, ‖α w‖ ≤ 1) ∧ (∀ z, ‖β z‖ ≤ 1) ∧
              C_imp * (X ^ (-C₂ / (3 * (Module.finrank ℚ ℚ : ℝ))) +
                Y ^ (-1 / (6 * (Module.finrank ℚ ℚ : ℝ)))) *
                X * Y * (Real.log (X * Y)) ^ C_K <
                  ‖bilinearKernelSum b 4 X Y δ ε t₁ t₂ α β γ‖ := by
  classical
  obtain ⟨hchi_mul, hchi_neg, hchi_sq⟩ := chiFourInt_props
  let γ : coprimeSubmonoid ℚ 4 → coprimeSubmonoid ℚ 4 → ℂ := fun w z ↦
    (chiFourInt (Rat.ringOfIntegersEquiv (z : 𝓞 ℚ))) ^
      (ArithmeticFunction.cardFactors (Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)})))
  let A_bad : Set ℕ := {n : ℕ | Even (ArithmeticFunction.cardFactors n)}
  have hper : ∀ w z₁ z₂ : coprimeSubmonoid ℚ 4,
      ((Ideal.absNorm (Ideal.span {(w : 𝓞 ℚ)}) : 𝓞 ℚ) ∣ (z₁ : 𝓞 ℚ) - (z₂ : 𝓞 ℚ)) →
      ((4 : 𝓞 ℚ) ∣ (z₁ : 𝓞 ℚ) - (z₂ : 𝓞 ℚ)) → γ w z₁ = γ w z₂ := fun w z₁ z₂ _ ⟨c, hc⟩ ↦ by
    have hcZ : Rat.ringOfIntegersEquiv (z₁ : 𝓞 ℚ) - Rat.ringOfIntegersEquiv (z₂ : 𝓞 ℚ) =
        4 * Rat.ringOfIntegersEquiv c := by
      simpa [map_sub, map_mul, map_ofNat] using congrArg Rat.ringOfIntegersEquiv hc
    dsimp [γ, chiFourInt]
    rw [show Rat.ringOfIntegersEquiv (z₁ : 𝓞 ℚ) % 4 =
      Rat.ringOfIntegersEquiv (z₂ : 𝓞 ℚ) % 4 by omega]
  refine ⟨γ, A_bad, ?_, ?_, ?_, hper, ?_, ?_⟩
  · intro w z; right; dsimp [γ]
    rw [← pow_mul, mul_comm, pow_mul, hchi_sq _ (odd_of_mem_coprimeSubmonoid_four z), one_pow]
  · intro w z₁ z₂; dsimp [γ]; rw [map_mul, hchi_mul, mul_pow]
  · intro w₁ w₂ z; dsimp [γ]
    have hn1 := Nat.ne_of_gt (pos_absNorm_of_mem_coprimeSubmonoid w₁)
    have hn2 := Nat.ne_of_gt (pos_absNorm_of_mem_coprimeSubmonoid w₂)
    have hmul_norm : Ideal.absNorm (Ideal.span {(w₁ : 𝓞 ℚ) * (w₂ : 𝓞 ℚ)}) =
        Ideal.absNorm (Ideal.span {(w₁ : 𝓞 ℚ)}) * Ideal.absNorm (Ideal.span {(w₂ : 𝓞 ℚ)}) := by
      rw [absNorm_span_rat, absNorm_span_rat, absNorm_span_rat, map_mul, Int.natAbs_mul]
    rw [hmul_norm, ArithmeticFunction.cardFactors_mul hn1 hn2, pow_add]
  · intro w hw
    have hγ_odd : ∀ z : coprimeSubmonoid ℚ 4,
        γ w z = chiFourInt (Rat.ringOfIntegersEquiv (z : 𝓞 ℚ)) := fun z ↦ by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hw; dsimp [γ]
      rw [hm, pow_add, pow_one, pow_mul, hchi_sq _ (odd_of_mem_coprimeSubmonoid_four z), one_pow,
        one_mul]
    set S := ∑ ξ ∈ coprimeModulusFinset 4 w, evalKernelMod γ w ξ
    have hneg_sum : S = -S := by
      dsimp [S]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun ξ _ ↦ -ξ)
        (fun ξ hξ ↦ by
          rw [mem_coprimeModulusFinset_iff] at hξ ⊢; rw [map_neg]; exact ⟨hξ.1, hξ.2.neg⟩)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun ξ hξ ↦ ⟨-ξ, by
          rw [mem_coprimeModulusFinset_iff] at hξ ⊢; rw [map_neg]; exact ⟨hξ.1, hξ.2.neg⟩,
          neg_neg ξ⟩)
        fun ξ hξ ↦ ?_
      have hr := repOfCoprimeQuotient_mem_coprimeSubmonoid hξ
      let z : coprimeSubmonoid ℚ 4 := ⟨repOfCoprimeQuotient 4 w ξ, hr⟩
      have hnz : (-repOfCoprimeQuotient 4 w ξ) ∈ coprimeSubmonoid ℚ 4 := by
        rw [mem_coprimeSubmonoid_iff, Ideal.span_singleton_neg, neg_ne_zero]; exact hr
      let nz : coprimeSubmonoid ℚ 4 := ⟨-repOfCoprimeQuotient 4 w ξ, hnz⟩
      have hξ_mk := mk_repOfCoprimeQuotient 4 w ξ
      rw [← hξ_mk, evalKernelMod_mk (by decide) hper w z,
        show -Ideal.Quotient.mk _ (z : 𝓞 ℚ) = Ideal.Quotient.mk _ (nz : 𝓞 ℚ) by
          simp [z, nz, map_neg],
        evalKernelMod_mk (by decide) hper w nz, hγ_odd z, hγ_odd nz]
      simp only [nz, z, map_neg, hchi_neg, neg_neg]
    exact (mul_eq_zero.mp (by linear_combination hneg_sum : (2 : ℂ) * S = 0)).resolve_left
      (by norm_num)
  · intro C_K C_imp C₂ hCK hCimp hC₂0 _
    let η : ℝ := min (C₂ / 3) (1 / 6)
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    let k : ℕ := ⌈C_K⌉₊
    obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp <|
      (tendsto_order.mp (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)).2
        (η ^ k / (256 * C_imp * (2 : ℝ) ^ C_K)) (by positivity)
    let t : ℝ := max 3 ((max 1 U₀) / η)
    have ht3 : 3 ≤ t := le_max_left _ _
    have hηt_ge_U₀ : U₀ ≤ η * t := by
      have := (div_le_iff₀ hη).mp (le_max_right 3 (max 1 U₀ / η))
      linarith [le_max_right 1 U₀]
    let X : ℝ := Real.exp t
    have hX8 : 8 ≤ X := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h3; norm_num at h3
      exact h3.trans (Real.exp_le_exp.mpr ht3)
    refine ⟨X, X, by linarith, le_rfl, 1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1,
      fun _ ↦ by simp, fun _ ↦ by simp, ?_⟩
    set S1 := coprimeTranslateFinset b 4 X 1 1
    have hγ1 : ∀ w ∈ S1, ∀ z ∈ S1, γ w z = 1 := fun _ _ z hz ↦ by
      have hmk := (mem_coprimeTranslateFinset_iff.mp hz).2
      rw [Units.val_one, mk_span_nat_rat_eq_one_iff] at hmk
      dsimp [γ, chiFourInt]
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne (by omega)).elim, one_pow]
    have hsum_eq : bilinearKernelSum b 4 X X 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) γ =
        ((S1.card : ℝ) ^ 2 : ℝ) := by
      rw [bilinearKernelSum_def, show ∑ w ∈ S1, ∑ z ∈ S1, (1 : ℂ) * 1 * γ w z =
        ∑ _w ∈ S1, ∑ _z ∈ S1, (1 : ℂ) from Finset.sum_congr rfl fun w hw ↦
          Finset.sum_congr rfl fun z hz ↦ by simp [hγ1 w hw z hz]]
      simp [sq]
    have hcard_ge : X / 8 ≤ (S1.card : ℝ) := by
      let N : ℕ := ⌊X⌋₊ / 4
      have hmod1_j : ∀ j : ℕ, Ideal.Quotient.mk (Ideal.span {((4 : ℕ) : 𝓞 ℚ)})
          (Rat.ringOfIntegersEquiv.symm (4 * (j : ℤ) + 1)) = 1 := fun j ↦ by
        rw [mk_span_nat_rat_eq_one_iff, RingEquiv.apply_symm_apply]; exact ⟨j, by ring⟩
      let g : ℕ → coprimeSubmonoid ℚ 4 := fun j ↦
        ⟨Rat.ringOfIntegersEquiv.symm (4 * (j : ℤ) + 1), by
          refine mem_coprimeSubmonoid_of_mk_eq_unit (fun h0 ↦ ?_) 1
            ((hmod1_j j).trans Units.val_one.symm)
          have : (4 : ℤ) * j + 1 = 0 := by
            simpa [map_add, map_mul, map_ofNat] using congrArg Rat.ringOfIntegersEquiv h0
          omega⟩
      have hmaps : ∀ j ∈ Finset.range N, g j ∈ S1 := fun j hj ↦ by
        have hjN := Finset.mem_range.mp hj
        rw [mem_coprimeTranslateFinset_iff,
          mem_normBoundedTranslateFinset_iff_of_rank_zero b 1 units_rank_rat]
        refine ⟨⟨(g j).2.1, ?_⟩, (hmod1_j j).trans Units.val_one.symm⟩
        rw [absNorm_span_rat]; dsimp [g]; rw [RingEquiv.apply_symm_apply,
          show (4 * (j : ℤ) + 1).natAbs = 4 * j + 1 by omega]
        exact (Nat.cast_le.mpr (by omega)).trans (Nat.floor_le (by linarith))
      have hinj : Set.InjOn g (Finset.range N) := fun j₁ _ j₂ _ h ↦ by
        have := congrArg (fun w : coprimeSubmonoid ℚ 4 ↦ Rat.ringOfIntegersEquiv (w : 𝓞 ℚ)) h
        simp only [g, RingEquiv.apply_symm_apply] at this; omega
      have hsub : N ≤ S1.card := by simpa using Finset.card_le_card_of_injOn g hmaps hinj
      have hN_cast : (⌊X⌋₊ : ℝ) ≤ 4 * (N : ℝ) + 3 := by exact_mod_cast (by omega : ⌊X⌋₊ ≤ 4 * N + 3)
      exact (by linarith [Nat.lt_floor_add_one X] : X / 8 ≤ (N : ℝ)).trans (Nat.cast_le.mpr hsub)
    have hlhs : X ^ 2 / 64 ≤ ‖bilinearKernelSum b 4 X X 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) γ‖ := by
      rw [hsum_eq, Complex.norm_of_nonneg (sq_nonneg _)]; nlinarith
    have hfinrank : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
    rw [hfinrank, mul_one, mul_one]
    have hrpow1 : X ^ (-C₂ / 3) ≤ Real.exp (-η * t) := by
      dsimp [X]; rw [← Real.exp_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_left (C₂ / 3) (1 / 6)])
    have hrpow2 : X ^ (-1 / 6 : ℝ) ≤ Real.exp (-η * t) := by
      dsimp [X]; rw [← Real.exp_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_right (C₂ / 3) (1 / 6)])
    have hlog_eq : Real.log (X * X) = 2 * t := by
      dsimp [X]; rw [← Real.exp_add, Real.log_exp]; ring
    have hlog_nonneg : 0 ≤ (Real.log (X * X)) ^ C_K := by rw [hlog_eq]; positivity
    have hlog_pow : (Real.log (X * X)) ^ C_K ≤ (2 : ℝ) ^ C_K * t ^ k := by
      rw [hlog_eq, Real.mul_rpow (by norm_num) (by linarith)]
      gcongr; rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C_K)
    have hsmall := hU₀ (η * t) hηt_ge_U₀
    have hsmall' : C_imp * (2 * Real.exp (-η * t)) * ((2 : ℝ) ^ C_K * t ^ k) < 1 / 64 := by
      have hηk : 0 < η ^ k := pow_pos hη k
      rw [mul_pow] at hsmall
      have hdiv := (lt_div_iff₀ (by positivity : 0 < 256 * C_imp * (2 : ℝ) ^ C_K)).mp hsmall
      have hcore := lt_of_mul_lt_mul_left
        (by linarith : η ^ k * (t ^ k * Real.exp (-(η * t)) * (256 * C_imp * (2 : ℝ) ^ C_K)) <
          η ^ k * 1) hηk.le
      rw [show -η * t = -(η * t) by ring]; linarith
    calc
      C_imp * (X ^ (-C₂ / 3) + X ^ (-1 / 6 : ℝ)) * X * X * (Real.log (X * X)) ^ C_K =
          X ^ 2 * (C_imp * (X ^ (-C₂ / 3) + X ^ (-1 / 6 : ℝ)) * (Real.log (X * X)) ^ C_K) := by ring
      _ ≤ X ^ 2 * (C_imp * (2 * Real.exp (-η * t)) * ((2 : ℝ) ^ C_K * t ^ k)) := by
        gcongr; linarith
      _ < X ^ 2 * (1 / 64) := mul_lt_mul_of_pos_left hsmall' (by positivity)
      _ ≤ ‖bilinearKernelSum b 4 X X 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) γ‖ := by linarith

end RationalWitnesses

end PaperLib.LargeSieve
