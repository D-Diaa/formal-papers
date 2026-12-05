module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import TauCeti.Analysis.Fourier.HessianMultiplier

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Beppo–Levi Spaces and Plancherel Identities

Homogeneous `L²` Beppo–Levi spaces `BL_h(E, F)` on a finite-dimensional real inner product `E`
valued in a complex Banach or Hilbert space `F`:
* `MeasureTheory.IsBeppoLevi`, `MeasureTheory.beppoLeviDirectionalLp`: membership, `L²`
  derivatives, multilinearity, basis characterization (`\label{def:fs-bl-space}`,
  `\label{prop:fs-bl-basic}`).
* `MeasureTheory.beppoLeviSeminormSq`, `MeasureTheory.beppoLeviSeminorm`,
  `MeasureTheory.dirOfMultiIndex`, `MeasureTheory.beppoLeviInner`: seminorm, multinomial formula,
  basis invariance, Cauchy–Schwarz (`\label{def:fs-bl-seminorm}`, `\label{prop:fs-bl-multiindex}`,
  `\label{thm:fs-bl-inner}`).
* `MeasureTheory.beppoLeviLaplacianLp`, `MeasureTheory.beppoLeviInner_two_eq_inner_laplacian`,
  `MeasureTheory.beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM`: Plancherel identities
  (`\label{thm:fs-bl-plancherel}`).
* `MeasureTheory.exists_nonzero_linear_isBeppoLevi_two_seminormSq_zero`,
  `MeasureTheory.exists_schwartz_isBeppoLevi_two_pos_finTwo`: witnesses
  (`\label{rem:fs-bl-witnesses}`).
-/

public section
noncomputable section
namespace MeasureTheory

open FourierTransform TemperedDistribution
open scoped ENNReal InnerProductSpace Laplacian LineDeriv Real SchwartzMap

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
private lemma toTemperedDistribution_injective : Function.Injective
    (Lp.toTemperedDistribution (E := E) (F := F) (μ := (volume : Measure E)) (p := 2)) :=
  fun _ _ h ↦ sub_eq_zero.1 <| (Submodule.mem_bot _).1 <|
    Lp.ker_toTemperedDistributionCLM_eq_bot (F := F) (μ := (volume : Measure E)) (p := 2) ▸
      LinearMap.mem_ker.2 (by simp [Lp.toTemperedDistributionCLM_apply, h])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
private lemma iteratedLineDerivOp_tem_apply_apply (u : 𝓢'(E, F)) :
    ∀ {h : ℕ} (m : Fin h → E) (φ : 𝓢(E, ℂ)),
      (∂^{m} u) φ = (-1 : ℂ) ^ h • u (∂^{m ∘ Fin.rev} φ)
  | 0, _, _ => by simp
  | _ + 1, m, φ => by
    rw [LineDeriv.iteratedLineDerivOp_succ_left, TemperedDistribution.lineDerivOp_apply_apply,
      map_neg, iteratedLineDerivOp_tem_apply_apply u (Fin.tail m),
      LineDeriv.iteratedLineDerivOp_succ_right (m ∘ Fin.rev) φ,
      show Fin.init (m ∘ Fin.rev) = Fin.tail m ∘ Fin.rev from funext fun _ ↦ by
        simp [Fin.init_def, Fin.tail_def, Fin.rev_castSucc],
      Function.comp_apply, Fin.rev_last, pow_succ', neg_one_mul, neg_smul]

omit [CompleteSpace F] in
private lemma iteratedLineDerivOp_comp_perm {h : ℕ} (u : 𝓢'(E, F)) (σ : Equiv.Perm (Fin h))
    (m : Fin h → E) : ∂^{m ∘ σ} u = ∂^{m} u := by
  ext φ; rw [iteratedLineDerivOp_tem_apply_apply, iteratedLineDerivOp_tem_apply_apply]
  let τ : Equiv.Perm (Fin h) :=
    ⟨fun k ↦ (σ k.rev).rev, fun k ↦ (σ.symm k.rev).rev, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hF : (𝓕 (∂^{(m ∘ Fin.rev) ∘ τ} φ) : 𝓢(E, ℂ)) = 𝓕 (∂^{m ∘ Fin.rev} φ) := by
    ext ξ; simp only [SchwartzMap.fourier_iteratedLineDerivOp_apply, Function.comp_apply]
    congr 1; exact Fintype.prod_equiv τ _ _ fun _ ↦ rfl
  rw [show (m ∘ σ) ∘ Fin.rev = (m ∘ Fin.rev) ∘ τ from by ext k; simp [τ],
    show ∂^{(m ∘ Fin.rev) ∘ τ} φ = ∂^{m ∘ Fin.rev} φ by
      simpa using congrArg (𝓕⁻ : _ → 𝓢(E, ℂ)) hF]

omit [CompleteSpace F] in
private lemma iteratedLineDerivOp_toTemperedDistribution : ∀ {h : ℕ} (m : Fin h → E)
    (φ : 𝓢(E, F)), ∂^{m} (φ : 𝓢'(E, F)) = ((∂^{m} φ : 𝓢(E, F)) : 𝓢'(E, F))
  | 0, _, _ => by simp
  | _ + 1, _, _ => by rw [LineDeriv.iteratedLineDerivOp_succ_left,
      iteratedLineDerivOp_toTemperedDistribution,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
      LineDeriv.iteratedLineDerivOp_succ_left]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma iteratedLineDerivOp_two {V : Type*} [LineDeriv E V V] (u : V) (v w : E) :
    ∂^{![v, w]} u = ∂_{v} (∂_{w} u) := by
  rw [LineDeriv.iteratedLineDerivOp_succ_left]; simp [Fin.tail_def]

omit [CompleteSpace F] in
private lemma iteratedLineDerivOp_update_eq {n : ℕ} (u : 𝓢'(E, F)) (m : Fin (n + 1) → E)
    (i : Fin (n + 1)) (x : E) :
    ∂^{Function.update m i x} u = ∂_{x} (∂^{Fin.tail (m ∘ Equiv.swap 0 i)} u) := by
  let σ := Equiv.swap (0 : Fin (n + 1)) i
  have hupd : Function.update m i x ∘ σ = Function.update (m ∘ σ) 0 x := by
    ext k; by_cases hk : k = 0
    · simp [hk, σ]
    · simp [Function.update_of_ne hk, Function.update_of_ne
        (fun h ↦ hk (σ.injective (h.trans (Equiv.swap_apply_left 0 i).symm)))]
  rw [← iteratedLineDerivOp_comp_perm u σ, hupd, LineDeriv.iteratedLineDerivOp_succ_left,
    show Fin.tail (Function.update (m ∘ σ) 0 x) = Fin.tail (m ∘ σ) from
      funext fun _ ↦ by simp [Fin.tail_def], Function.update_self]

/-! ### 1. Definition and `L²` Directional Derivatives (`\label{def:fs-bl-space}`) -/
/-- A tempered distribution `u : 𝓢'(E, F)` belongs to `BL_h(E, F)` when every `h`-fold iterated
directional derivative `∂^{m} u` is represented in `𝓢'(E, F)` by an element of `L²(E; F)`. -/
def IsBeppoLevi (h : ℕ) (u : 𝓢'(E, F)) : Prop :=
  ∀ m : Fin h → E, ∃ g : Lp F 2 (volume : Measure E), ∂^{m} u = (g : 𝓢'(E, F))

/-- Definitional equality for `MeasureTheory.IsBeppoLevi`. -/
theorem isBeppoLevi_def (h : ℕ) : (IsBeppoLevi (E := E) (F := F) h) = fun u ↦
    ∀ m : Fin h → E, ∃ g : Lp F 2 (volume : Measure E), ∂^{m} u = (g : 𝓢'(E, F)) := by rfl

/-- Characterization of `MeasureTheory.IsBeppoLevi h u`. -/
@[simp, grind =] theorem isBeppoLevi_iff {h : ℕ} {u : 𝓢'(E, F)} : IsBeppoLevi h u ↔
    ∀ m : Fin h → E, ∃ g : Lp F 2 (volume : Measure E), ∂^{m} u = (g : 𝓢'(E, F)) := by rfl

/-- The canonical `L²` representative of `∂^{m} u` for `u ∈ BL_h(E, F)`. -/
def beppoLeviDirectionalLp {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) (m : Fin h → E) :
    Lp F 2 (volume : Measure E) := Classical.choose (isBeppoLevi_iff.1 hu m)

/-- Definitional equality for `MeasureTheory.beppoLeviDirectionalLp`. -/
theorem beppoLeviDirectionalLp_def {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) (m : Fin h → E) :
    beppoLeviDirectionalLp hu m = Classical.choose (isBeppoLevi_iff.1 hu m) := by rfl

/-- `beppoLeviDirectionalLp hu m` represents `∂^{m} u` as a tempered distribution. -/
@[simp, grind =] theorem toTemperedDistribution_beppoLeviDirectionalLp {h : ℕ} {u : 𝓢'(E, F)}
    (hu : IsBeppoLevi h u) (m : Fin h → E) : (beppoLeviDirectionalLp hu m : 𝓢'(E, F)) = ∂^{m} u :=
  (Classical.choose_spec (isBeppoLevi_iff.1 hu m)).symm

/-- Uniqueness of the `L²` representative `beppoLeviDirectionalLp hu m`. -/
theorem beppoLeviDirectionalLp_unique {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    {m : Fin h → E} {g : Lp F 2 (volume : Measure E)} (hg : ∂^{m} u = (g : 𝓢'(E, F))) :
    beppoLeviDirectionalLp hu m = g :=
  toTemperedDistribution_injective ((toTemperedDistribution_beppoLeviDirectionalLp hu m).trans hg)

/-- Proof irrelevance for `beppoLeviDirectionalLp` with respect to `hu : IsBeppoLevi h u`. -/
theorem beppoLeviDirectionalLp_congr {h : ℕ} {u : 𝓢'(E, F)} (hu₁ hu₂ : IsBeppoLevi h u)
    (m : Fin h → E) : beppoLeviDirectionalLp hu₁ m = beppoLeviDirectionalLp hu₂ m :=
  beppoLeviDirectionalLp_unique hu₁ (toTemperedDistribution_beppoLeviDirectionalLp hu₂ m).symm

/-- The zero tempered distribution belongs to `BL_h(E, F)` for all `h`. -/
theorem isBeppoLevi_zero (h : ℕ) : IsBeppoLevi h (0 : 𝓢'(E, F)) := fun _ ↦ ⟨0, by simp⟩

/-- Closure of `BL_h(E, F)` under addition. -/
theorem IsBeppoLevi.add {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u) (hv : IsBeppoLevi h v) :
    IsBeppoLevi h (u + v) := fun m ↦ ⟨beppoLeviDirectionalLp hu m + beppoLeviDirectionalLp hv m,
  by simp [LineDeriv.iteratedLineDerivOp_add]⟩

/-- Closure of `BL_h(E, F)` under negation. -/
theorem IsBeppoLevi.neg {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) : IsBeppoLevi h (-u) :=
  fun m ↦ ⟨-beppoLeviDirectionalLp hu m, by simp [LineDeriv.iteratedLineDerivOp_neg]⟩

/-- Closure of `BL_h(E, F)` under subtraction. -/
theorem IsBeppoLevi.sub {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u) (hv : IsBeppoLevi h v) :
    IsBeppoLevi h (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Closure of `BL_h(E, F)` under complex scalar multiplication. -/
theorem IsBeppoLevi.smul {h : ℕ} (c : ℂ) {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    IsBeppoLevi h (c • u) :=
  fun m ↦ ⟨c • beppoLeviDirectionalLp hu m, by simp [LineDeriv.iteratedLineDerivOp_smul]⟩

/-- All `L²` directional derivatives of `0` vanish. -/
@[simp] theorem beppoLeviDirectionalLp_zero (h : ℕ) (m : Fin h → E) :
    beppoLeviDirectionalLp (isBeppoLevi_zero (E := E) (F := F) h) m = 0 :=
  beppoLeviDirectionalLp_unique _ (by simp)

/-- Additivity of `beppoLeviDirectionalLp` in the distribution slot. -/
theorem beppoLeviDirectionalLp_add {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) (m : Fin h → E) : beppoLeviDirectionalLp (hu.add hv) m =
      beppoLeviDirectionalLp hu m + beppoLeviDirectionalLp hv m :=
  beppoLeviDirectionalLp_unique _ (by simp [LineDeriv.iteratedLineDerivOp_add])

/-- Negation compatibility of `beppoLeviDirectionalLp` in the distribution slot. -/
theorem beppoLeviDirectionalLp_neg {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) (m : Fin h → E) :
    beppoLeviDirectionalLp hu.neg m = -beppoLeviDirectionalLp hu m :=
  beppoLeviDirectionalLp_unique _ (by simp [LineDeriv.iteratedLineDerivOp_neg])

/-- Subtraction compatibility of `beppoLeviDirectionalLp` in the distribution slot. -/
theorem beppoLeviDirectionalLp_sub {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) (m : Fin h → E) : beppoLeviDirectionalLp (hu.sub hv) m =
      beppoLeviDirectionalLp hu m - beppoLeviDirectionalLp hv m := beppoLeviDirectionalLp_unique _
  (by simp [sub_eq_add_neg, LineDeriv.iteratedLineDerivOp_add, LineDeriv.iteratedLineDerivOp_neg])

/-- `ℂ`-homogeneity of `beppoLeviDirectionalLp` in the distribution slot. -/
theorem beppoLeviDirectionalLp_smul {h : ℕ} (c : ℂ) {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (m : Fin h → E) : beppoLeviDirectionalLp (hu.smul c) m = c • beppoLeviDirectionalLp hu m :=
  beppoLeviDirectionalLp_unique _ (by simp [LineDeriv.iteratedLineDerivOp_smul])

/-! ### 2. Symmetry, Multilinearity, and Basis Characterization (`\label{prop:fs-bl-basic}`) -/
/-- `beppoLeviDirectionalLp` is symmetric under permutations of the direction slots. -/
theorem beppoLeviDirectionalLp_perm {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (σ : Equiv.Perm (Fin h)) (m : Fin h → E) :
    beppoLeviDirectionalLp hu (m ∘ σ) = beppoLeviDirectionalLp hu m :=
  beppoLeviDirectionalLp_unique hu <| by simp [iteratedLineDerivOp_comp_perm]

/-- `beppoLeviDirectionalLp` is real-homogeneous in each direction coordinate. -/
theorem beppoLeviDirectionalLp_smul_dir {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (m : Fin h → E) (i : Fin h) (c : ℝ) (v : E) :
    beppoLeviDirectionalLp hu (Function.update m i (c • v)) =
      (c : ℂ) • beppoLeviDirectionalLp hu (Function.update m i v) := by
  cases h with | zero => exact Fin.elim0 i | succ _ =>
    exact beppoLeviDirectionalLp_unique hu (by simp [iteratedLineDerivOp_update_eq,
      LineDeriv.lineDerivOp_left_smul, ← Complex.coe_smul, Lp.toTemperedDistribution_smul])

/-- `beppoLeviDirectionalLp` is additive in each direction coordinate. -/
theorem beppoLeviDirectionalLp_add_dir {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (m : Fin h → E) (i : Fin h) (v w : E) : beppoLeviDirectionalLp hu (Function.update m i
      (v + w)) = beppoLeviDirectionalLp hu (Function.update m i v) +
      beppoLeviDirectionalLp hu (Function.update m i w) := by
  cases h with | zero => exact Fin.elim0 i | succ _ =>
    exact beppoLeviDirectionalLp_unique hu (by simp [iteratedLineDerivOp_update_eq,
      LineDeriv.lineDerivOp_left_add, Lp.toTemperedDistribution_add])

/-- Setting any direction coordinate to `0` makes `beppoLeviDirectionalLp` vanish. -/
theorem beppoLeviDirectionalLp_zero_dir {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (m : Fin h → E) (i : Fin h) : beppoLeviDirectionalLp hu (Function.update m i 0) = 0 := by
  simpa using beppoLeviDirectionalLp_smul_dir hu m i 0 0

/-- Finite additivity of `beppoLeviDirectionalLp` in any single direction coordinate. -/
theorem beppoLeviDirectionalLp_sum_dir {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (m : Fin h → E) (i : Fin h) {κ : Type*} (s : Finset κ) (f : κ → E) :
    beppoLeviDirectionalLp hu (Function.update m i (∑ j ∈ s, f j)) =
      ∑ j ∈ s, beppoLeviDirectionalLp hu (Function.update m i (f j)) := by
  classical induction s using Finset.induction with
  | empty => simp [beppoLeviDirectionalLp_zero_dir]
  | @insert _ s ha ih => simp [Finset.sum_insert ha, beppoLeviDirectionalLp_add_dir, ih]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- Basis expansion of an iterated directional derivative along a finite orthonormal basis. -/
theorem iteratedLineDerivOp_eq_sum_basis {h : ℕ} {u : 𝓢'(E, F)} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : Fin h → E) : ∂^{m} u =
      ∑ σ : Fin h → ι, (∏ k : Fin h, (⟪m k, b (σ k)⟫_ℝ : ℂ)) • ∂^{fun k ↦ b (σ k)} u := by
  match h with
  | 0 => simp
  | n + 1 =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, show m 0 = ∑ j : ι, ⟪m 0, b j⟫_ℝ • b j from by
      simpa only [real_inner_comm] using (b.sum_repr' (m 0)).symm, LineDeriv.lineDerivOp_left_sum]
    simp_rw [LineDeriv.lineDerivOp_left_smul, ← Complex.coe_smul,
      iteratedLineDerivOp_eq_sum_basis b (Fin.tail m), LineDeriv.lineDerivOp_sum,
      LineDeriv.lineDerivOp_smul, Finset.smul_sum, ← Fintype.sum_prod_type']
    let e : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) := ⟨fun p ↦ Fin.cons p.1 p.2,
      fun σ ↦ (σ 0, Fin.tail σ), fun _ ↦ Prod.ext rfl (by ext k; simp), Fin.cons_self_tail⟩
    refine Fintype.sum_equiv e _ _ fun ⟨i, τ⟩ ↦ ?_
    rw [smul_smul, Fin.prod_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]; congr 2

/-- Characterization of `IsBeppoLevi h u` on any finite orthonormal basis of `E`. -/
theorem isBeppoLevi_iff_basis {h : ℕ} {u : 𝓢'(E, F)} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : IsBeppoLevi h u ↔ ∀ σ : Fin h → ι,
      ∃ g : Lp F 2 (volume : Measure E), ∂^{fun k ↦ b (σ k)} u = (g : 𝓢'(E, F)) := by
  refine ⟨fun hu σ ↦ (isBeppoLevi_iff.1 hu) _, fun hb ↦ isBeppoLevi_iff.2 fun m ↦ ?_⟩
  choose g hg using hb
  exact ⟨∑ σ : Fin h → ι, (∏ k : Fin h, (⟪m k, b (σ k)⟫_ℝ : ℂ)) • g σ, by
    simp [iteratedLineDerivOp_eq_sum_basis b m, Lp.toTemperedDistribution_sum, hg]⟩

/-- Basis expansion of `beppoLeviDirectionalLp hu m` along any orthonormal basis of `E`. -/
theorem beppoLeviDirectionalLp_eq_sum_basis {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (m : Fin h → E) :
    beppoLeviDirectionalLp hu m = ∑ σ : Fin h → ι,
      (∏ k : Fin h, (⟪m k, b (σ k)⟫_ℝ : ℂ)) • beppoLeviDirectionalLp hu (fun k ↦ b (σ k)) :=
  beppoLeviDirectionalLp_unique hu <| by
    simp [iteratedLineDerivOp_eq_sum_basis b m, Lp.toTemperedDistribution_sum]

/-- Order-`0` Beppo–Levi space coincides with `L²(E; F)`. -/
theorem isBeppoLevi_zero_iff {u : 𝓢'(E, F)} :
    IsBeppoLevi 0 u ↔ ∃ g : Lp F 2 (volume : Measure E), u = (g : 𝓢'(E, F)) :=
  ⟨fun hu ↦ let ⟨g, hg⟩ := isBeppoLevi_iff.1 hu Fin.elim0; ⟨g, by simpa using hg⟩,
    fun ⟨g, hg⟩ ↦ isBeppoLevi_iff.2 fun _ ↦ ⟨g, by simpa using hg⟩⟩

/-- Any distribution whose `h`-fold directional derivatives vanish belongs to `BL_h(E, F)`. -/
theorem isBeppoLevi_of_iteratedLineDerivOp_eq_zero {h : ℕ} {u : 𝓢'(E, F)}
    (hu : ∀ m : Fin h → E, ∂^{m} u = 0) : IsBeppoLevi h u := fun m ↦ ⟨0, by simp [hu m]⟩

/-- The `L²` directional derivatives vanish when `∂^{m} u = 0` for all `m`. -/
theorem beppoLeviDirectionalLp_of_iteratedLineDerivOp_eq_zero {h : ℕ} {u : 𝓢'(E, F)}
    (hu0 : ∀ m : Fin h → E, ∂^{m} u = 0) (m : Fin h → E) :
    beppoLeviDirectionalLp (isBeppoLevi_of_iteratedLineDerivOp_eq_zero hu0) m = 0 :=
  beppoLeviDirectionalLp_unique _ (by simp [hu0 m])

/-- Every Schwartz function `φ : 𝓢(E, F)` belongs to `BL_h(E, F)` for all `h`. -/
theorem isBeppoLevi_schwartz (h : ℕ) (φ : 𝓢(E, F)) : IsBeppoLevi h (φ : 𝓢'(E, F)) := fun m ↦
  ⟨(∂^{m} φ).toLp 2, by simp [iteratedLineDerivOp_toTemperedDistribution]⟩

/-- The `L²` directional derivatives of a Schwartz function equal `(∂^{m} φ).toLp 2`. -/
@[simp] theorem beppoLeviDirectionalLp_schwartz (h : ℕ) (φ : 𝓢(E, F)) (m : Fin h → E) :
    beppoLeviDirectionalLp (isBeppoLevi_schwartz h φ) m = (∂^{m} φ).toLp 2 :=
  beppoLeviDirectionalLp_unique _ <| by simp [iteratedLineDerivOp_toTemperedDistribution]

/-! ### 3. Beppo–Levi Seminorm and Multinomial Formula (`\label{def:fs-bl-seminorm}`) -/
/-- The squared Beppo–Levi seminorm `|u|_{BL_h}²` of `u ∈ BL_h(E, F)`. -/
def beppoLeviSeminormSq {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) : ℝ :=
  ∑ σ : Fin h → Fin (Module.finrank ℝ E),
    ‖beppoLeviDirectionalLp hu (fun k ↦ stdOrthonormalBasis ℝ E (σ k))‖ ^ 2

/-- Definitional equality for `MeasureTheory.beppoLeviSeminormSq`. -/
theorem beppoLeviSeminormSq_def {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminormSq hu = ∑ σ : Fin h → Fin (Module.finrank ℝ E),
      ‖beppoLeviDirectionalLp hu (fun k ↦ stdOrthonormalBasis ℝ E (σ k))‖ ^ 2 := by rfl

/-- Nonnegativity of the squared Beppo–Levi seminorm `|u|_{BL_h}²`. -/
theorem beppoLeviSeminormSq_nonneg {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    0 ≤ beppoLeviSeminormSq hu :=
  beppoLeviSeminormSq_def hu ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Beppo–Levi seminorm `|u|_{BL_h} = √(|u|_{BL_h}²)` of `u ∈ BL_h(E, F)`. -/
def beppoLeviSeminorm {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) : ℝ :=
  Real.sqrt (beppoLeviSeminormSq hu)

/-- Definitional equality for `MeasureTheory.beppoLeviSeminorm`. -/
theorem beppoLeviSeminorm_def {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminorm hu = Real.sqrt (beppoLeviSeminormSq hu) := by rfl

/-- Nonnegativity of the Beppo–Levi seminorm `|u|_{BL_h}`. -/
theorem beppoLeviSeminorm_nonneg {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    0 ≤ beppoLeviSeminorm hu := beppoLeviSeminorm_def hu ▸ Real.sqrt_nonneg _

/-- Squaring `beppoLeviSeminorm hu` recovers `beppoLeviSeminormSq hu`. -/
theorem beppoLeviSeminorm_sq {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminorm hu ^ 2 = beppoLeviSeminormSq hu :=
  beppoLeviSeminorm_def hu ▸ Real.sq_sqrt (beppoLeviSeminormSq_nonneg hu)

/-- The squared Beppo–Levi seminorm of `0` vanishes. -/
@[simp] theorem beppoLeviSeminormSq_zero (h : ℕ) :
    beppoLeviSeminormSq (isBeppoLevi_zero (E := E) (F := F) h) = 0 := by
  simp [beppoLeviSeminormSq_def]

/-- The Beppo–Levi seminorm of `0` vanishes. -/
@[simp] theorem beppoLeviSeminorm_zero (h : ℕ) :
    beppoLeviSeminorm (isBeppoLevi_zero (E := E) (F := F) h) = 0 := by
  simp [beppoLeviSeminorm_def]

/-- Negation invariance of `beppoLeviSeminormSq`. -/
theorem beppoLeviSeminormSq_neg {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminormSq hu.neg = beppoLeviSeminormSq hu := by
  simp_rw [beppoLeviSeminormSq_def, beppoLeviDirectionalLp_neg hu, norm_neg]

/-- Negation invariance of `beppoLeviSeminorm`. -/
theorem beppoLeviSeminorm_neg {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminorm hu.neg = beppoLeviSeminorm hu := by
  rw [beppoLeviSeminorm_def, beppoLeviSeminorm_def, beppoLeviSeminormSq_neg]

/-- Quadratic scalar homogeneity of `beppoLeviSeminormSq`. -/
theorem beppoLeviSeminormSq_smul {h : ℕ} (c : ℂ) {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminormSq (hu.smul c) = ‖c‖ ^ 2 * beppoLeviSeminormSq hu := by
  simp_rw [beppoLeviSeminormSq_def, beppoLeviDirectionalLp_smul c hu, norm_smul, mul_pow,
    ← Finset.mul_sum]

/-- Absolute homogeneity of `beppoLeviSeminorm`. -/
theorem beppoLeviSeminorm_smul {h : ℕ} (c : ℂ) {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminorm (hu.smul c) = ‖c‖ * beppoLeviSeminorm hu := by
  rw [beppoLeviSeminorm_def, beppoLeviSeminormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← beppoLeviSeminorm_def]

/-- Triangle inequality for the Beppo–Levi seminorm on `BL_h(E, F)`. -/
theorem beppoLeviSeminorm_add_le {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) :
    beppoLeviSeminorm (hu.add hv) ≤ beppoLeviSeminorm hu + beppoLeviSeminorm hv := by
  let x := WithLp.toLp 2 fun σ : Fin h → Fin (Module.finrank ℝ E) ↦
    beppoLeviDirectionalLp hu (fun k ↦ stdOrthonormalBasis ℝ E (σ k))
  let y := WithLp.toLp 2 fun σ : Fin h → Fin (Module.finrank ℝ E) ↦
    beppoLeviDirectionalLp hv (fun k ↦ stdOrthonormalBasis ℝ E (σ k))
  simpa [beppoLeviSeminorm_def, beppoLeviSeminormSq_def, PiLp.norm_eq_of_L2, x, y,
    beppoLeviDirectionalLp_add hu hv] using norm_add_le x y

/-- `|u|_{BL_h}² = 0` if and only if all `h`-th directional derivatives vanish in `𝓢'`. -/
theorem beppoLeviSeminormSq_eq_zero_iff {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminormSq hu = 0 ↔ ∀ m : Fin h → E, ∂^{m} u = 0 := by
  refine ⟨fun h0 m ↦ ?_, fun h0 ↦ beppoLeviSeminormSq_def hu ▸ Finset.sum_eq_zero fun _ _ ↦ by
    rw [beppoLeviDirectionalLp_unique hu (g := 0) (by simp [h0]), norm_zero, sq, mul_zero]⟩
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
    (beppoLeviSeminormSq_def hu ▸ h0)
  rw [iteratedLineDerivOp_eq_sum_basis (stdOrthonormalBasis ℝ E) m]
  exact Finset.sum_eq_zero fun σ _ ↦ by simp [← toTemperedDistribution_beppoLeviDirectionalLp hu,
    norm_eq_zero.1 (sq_eq_zero_iff.1 (ht σ (Finset.mem_univ σ)))]

/-- `|u|_{BL_h} = 0` if and only if all `h`-th directional derivatives vanish in `𝓢'`. -/
theorem beppoLeviSeminorm_eq_zero_iff {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviSeminorm hu = 0 ↔ ∀ m : Fin h → E, ∂^{m} u = 0 := by
  rw [beppoLeviSeminorm_def, Real.sqrt_eq_zero (beppoLeviSeminormSq_nonneg hu),
    beppoLeviSeminormSq_eq_zero_iff]

/-- The tuple of `h` basis directions associated to a multi-index `α : ι → ℕ` summing to `h`. -/
def dirOfMultiIndex {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {h : ℕ} (α : ι → ℕ) (hα : ∑ i : ι, α i = h) : Fin h → E :=
  fun k ↦ b ((Fintype.equivFinOfCardEq (α := Σ j : ι, Fin (α j)) (by simp [hα])).symm k).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional equality for `MeasureTheory.dirOfMultiIndex`. -/
theorem dirOfMultiIndex_def {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {h : ℕ} (α : ι → ℕ) (hα : ∑ i : ι, α i = h) : dirOfMultiIndex b α hα = fun k ↦
      b ((Fintype.equivFinOfCardEq (α := Σ j : ι, Fin (α j)) (by simp [hα])).symm k).1 := by rfl

private def countFiber {ι : Type*} [DecidableEq ι] {h : ℕ} (σ : Fin h → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun k ↦ σ k = i).card

private lemma sum_countFiber {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℕ} (σ : Fin h → ι) :
    ∑ i : ι, countFiber σ i = h := by
  simpa [countFiber] using (Finset.card_eq_sum_card_fiberwise (f := σ)
    (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm

private lemma countFiber_symm_fst {ι : Type*} [DecidableEq ι] {h : ℕ}
    {α : ι → ℕ} (e : (Σ j : ι, Fin (α j)) ≃ Fin h) :
    countFiber (fun k : Fin h ↦ (e.symm k).1) = α := by
  ext i; rw [countFiber, ← Fintype.card_subtype]
  let e₂ : Fin (α i) ≃ {p : Σ j : ι, Fin (α j) // p.1 = i} := ⟨fun j ↦ ⟨⟨i, j⟩, rfl⟩,
    fun ⟨⟨_, r⟩, h⟩ ↦ h ▸ r, fun _ ↦ rfl, fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl⟩
  simpa using Fintype.card_congr ((Equiv.subtypeEquiv e.symm fun _ ↦ .rfl).trans e₂.symm)

private lemma perm_of_countFiber_eq {ι : Type*} [DecidableEq ι] {h : ℕ}
    (σ τ : Fin h → ι) (hfib : countFiber σ = countFiber τ) :
    ∃ ρ : Equiv.Perm (Fin h), σ ∘ ρ = τ := by
  let ψ (i : ι) := Fintype.equivOfCardEq (show Fintype.card {k : Fin h // τ k = i} =
    Fintype.card {k : Fin h // σ k = i} by
      simpa [countFiber, Fintype.card_subtype] using (congrFun hfib i).symm)
  exact ⟨(Equiv.sigmaFiberEquiv τ).symm.trans ((Equiv.sigmaCongrRight ψ).trans
    (Equiv.sigmaFiberEquiv σ)), funext fun k ↦ (ψ (τ k) ⟨k, rfl⟩).2⟩

private lemma card_filter_countFiber_mul_prod_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℕ} (α : ι → ℕ) (hα : ∑ i : ι, α i = h) :
    (Finset.univ.filter fun σ : Fin h → ι ↦ countFiber σ = α).card *
      ∏ i : ι, (α i).factorial = h.factorial := by
  let s := Finset.univ.filter fun σ : Fin h → ι ↦ countFiber σ = α
  let f (φ : (Σ i : ι, Fin (α i)) ≃ Fin h) : Fin h → ι := fun k ↦ (φ.symm k).1
  have hfib (σ : Fin h → ι) (hσ : σ ∈ s) :
      (Finset.univ.filter fun φ ↦ f φ = σ).card = ∏ i : ι, (α i).factorial := by
    let Φ : (∀ i : ι, Fin (α i) ≃ {k : Fin h // σ k = i}) ≃ {φ // f φ = σ} :=
      ⟨fun ψ ↦ ⟨(Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv σ), funext fun _ ↦ rfl⟩,
        fun ⟨φ, hφ⟩ i ↦ ⟨fun j ↦ ⟨φ ⟨i, j⟩, by simpa [f] using (congrFun hφ (φ ⟨i, j⟩)).symm⟩,
          fun ⟨k, hk⟩ ↦ Fin.cast (congrArg α ((congrFun hφ k).trans hk)) (φ.symm k).2,
          fun j ↦ Fin.ext <| by
            simpa using congrArg (fun p : Σ j, Fin (α j) ↦ p.2.val) (φ.symm_apply_apply ⟨i, j⟩),
          fun ⟨k, hk⟩ ↦ Subtype.ext <| by
            have hi : (φ.symm k).1 = i := (congrFun hφ k).trans hk
            have hq : (⟨i, Fin.cast (congrArg α hi) (φ.symm k).2⟩ : Σ j, Fin (α j)) = φ.symm k :=
              Sigma.ext hi.symm ((Fin.heq_ext_iff (congrArg α hi.symm)).2 rfl)
            dsimp; rw [hq, φ.apply_symm_apply]⟩,
        fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl,
        fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun ⟨_, _⟩ ↦ rfl)⟩
    rw [← Fintype.card_subtype, ← Fintype.card_congr Φ, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hc : Fintype.card {k : Fin h // σ k = i} = Fintype.card (Fin (α i)) := by
      simpa [countFiber, Fintype.card_subtype] using congrFun (Finset.mem_filter.1 hσ).2 i
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hc))]
    change Fintype.card (Equiv.Perm (Fin (α i))) = _; simp [Fintype.card_perm]
  have hcard : Fintype.card ((Σ i : ι, Fin (α i)) ≃ Fin h) = h.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr
      (Fintype.equivFinOfCardEq (n := h) (by simp [hα])) (Equiv.refl (Fin h)))]
    change Fintype.card (Equiv.Perm (Fin h)) = h.factorial; simp [Fintype.card_perm]
  rw [← hcard, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := s)
    fun φ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, countFiber_symm_fst φ⟩,
    Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]; rfl

/-- Multinomial multi-index expansion along any finite orthonormal basis `b` of `E`. -/
theorem sum_norm_sq_basis_eq_sum_multiindex {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) :
    (∑ σ : Fin h → ι, ‖beppoLeviDirectionalLp hu (fun k ↦ b (σ k))‖ ^ 2) =
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset ι) h).attach,
        ((h.factorial : ℝ) / ∏ i : ι, ((α.1 i).factorial : ℝ)) * ‖beppoLeviDirectionalLp hu
          (dirOfMultiIndex b α.1 (Finset.mem_piAntidiag.1 α.2).1)‖ ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := countFiber) (t := Finset.piAntidiag Finset.univ h)
    (fun σ _ ↦ Finset.mem_piAntidiag.2 ⟨sum_countFiber σ, fun _ _ ↦ Finset.mem_univ _⟩),
    ← Finset.sum_attach (Finset.piAntidiag Finset.univ h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα : ∑ i : ι, α.1 i = h := (Finset.mem_piAntidiag.1 α.2).1
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Fin h → ι ↦ countFiber σ = α.1),
      ‖beppoLeviDirectionalLp hu (fun k ↦ b (σ k))‖ ^ 2 =
        ‖beppoLeviDirectionalLp hu (dirOfMultiIndex b α.1 hα)‖ ^ 2 := fun σ hσ ↦ by
    obtain ⟨ρ, hρ⟩ := perm_of_countFiber_eq σ _
      ((Finset.mem_filter.1 hσ).2.trans (countFiber_symm_fst _).symm)
    rw [← show (fun k ↦ b (σ k)) ∘ ρ = dirOfMultiIndex b α.1 hα from
      funext fun k ↦ congrArg b (congrFun hρ k), beppoLeviDirectionalLp_perm]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1; rw [eq_div_iff
    (by exact_mod_cast (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α.1 i)).ne')]
  exact_mod_cast card_filter_countFiber_mul_prod_factorial α.1 hα

/-- Multinomial multi-index expansion of `beppoLeviSeminormSq` on the standard basis of `E`. -/
theorem beppoLeviSeminormSq_eq_sum_multiindex_std {h : ℕ} {u : 𝓢'(E, F)}
    (hu : IsBeppoLevi h u) : beppoLeviSeminormSq hu =
      ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (Module.finrank ℝ E))) h).attach,
        ((h.factorial : ℝ) / ∏ i, ((α.1 i).factorial : ℝ)) *
          ‖beppoLeviDirectionalLp hu (dirOfMultiIndex (stdOrthonormalBasis ℝ E) α.1
            (Finset.mem_piAntidiag.1 α.2).1)‖ ^ 2 :=
  (beppoLeviSeminormSq_def hu).trans (sum_norm_sq_basis_eq_sum_multiindex hu _)

/-! ### 4. Order-2 Weak Laplacian (`beppoLeviLaplacianLp`) -/
/-- The `L²` weak Laplacian `Δ u` of an order-`2` Beppo–Levi distribution `u ∈ BL_2(E, F)`. -/
def beppoLeviLaplacianLp {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    Lp F 2 (volume : Measure E) := ∑ i : Fin (Module.finrank ℝ E),
  beppoLeviDirectionalLp hu ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]

/-- Definitional equality for `MeasureTheory.beppoLeviLaplacianLp`. -/
theorem beppoLeviLaplacianLp_def {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    beppoLeviLaplacianLp hu = ∑ i : Fin (Module.finrank ℝ E),
      beppoLeviDirectionalLp hu ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] := by rfl

/-- `beppoLeviLaplacianLp hu` represents `Δ u` as a tempered distribution. -/
@[simp, grind =] theorem toTemperedDistribution_beppoLeviLaplacianLp {u : 𝓢'(E, F)}
    (hu : IsBeppoLevi 2 u) : (beppoLeviLaplacianLp hu : 𝓢'(E, F)) = Δ u := by
  simp [beppoLeviLaplacianLp_def, Lp.toTemperedDistribution_sum,
    TemperedDistribution.laplacian_eq_sum (stdOrthonormalBasis ℝ E) u, iteratedLineDerivOp_two]

/-- Independence of `beppoLeviLaplacianLp` from the choice of finite orthonormal basis. -/
theorem beppoLeviLaplacianLp_eq_sum_basis {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) : beppoLeviLaplacianLp hu =
      ∑ i : ι, beppoLeviDirectionalLp hu ![b i, b i] := toTemperedDistribution_injective <| by
  simp [TemperedDistribution.laplacian_eq_sum b u, iteratedLineDerivOp_two]

/-- The `L²` weak Laplacian of `0` vanishes. -/
@[simp] theorem beppoLeviLaplacianLp_zero :
    beppoLeviLaplacianLp (isBeppoLevi_zero (E := E) (F := F) 2) = 0 := by
  simp [beppoLeviLaplacianLp_def]

/-- Additivity of `beppoLeviLaplacianLp`. -/
theorem beppoLeviLaplacianLp_add {u v : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) :
    beppoLeviLaplacianLp (hu.add hv) = beppoLeviLaplacianLp hu + beppoLeviLaplacianLp hv := by
  simp [beppoLeviLaplacianLp_def, Finset.sum_add_distrib, beppoLeviDirectionalLp_add hu hv]

/-- Negation compatibility of `beppoLeviLaplacianLp`. -/
theorem beppoLeviLaplacianLp_neg {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    beppoLeviLaplacianLp hu.neg = -beppoLeviLaplacianLp hu := by
  simp [beppoLeviLaplacianLp_def, Finset.sum_neg_distrib, beppoLeviDirectionalLp_neg hu]

/-- Subtraction compatibility of `beppoLeviLaplacianLp`. -/
theorem beppoLeviLaplacianLp_sub {u v : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) :
    beppoLeviLaplacianLp (hu.sub hv) = beppoLeviLaplacianLp hu - beppoLeviLaplacianLp hv := by
  simp [beppoLeviLaplacianLp_def, Finset.sum_sub_distrib, beppoLeviDirectionalLp_sub hu hv]

/-- `ℂ`-homogeneity of `beppoLeviLaplacianLp`. -/
theorem beppoLeviLaplacianLp_smul (c : ℂ) {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    beppoLeviLaplacianLp (hu.smul c) = c • beppoLeviLaplacianLp hu := by
  simp [beppoLeviLaplacianLp_def, Finset.smul_sum, beppoLeviDirectionalLp_smul c hu]

/-- For a Schwartz function `φ`, `beppoLeviLaplacianLp` equals `(Δ φ).toLp 2`. -/
@[simp] theorem beppoLeviLaplacianLp_schwartz (φ : 𝓢(E, F)) :
    beppoLeviLaplacianLp (isBeppoLevi_schwartz 2 φ) = (Δ φ).toLp 2 :=
  toTemperedDistribution_injective <| by
    simp [TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

/-- Vanishing of `|u|_{BL_2}²` forces all second directional derivatives of `u` to vanish. -/
theorem lineDerivOp_lineDerivOp_eq_zero_of_beppoLeviSeminormSq_eq_zero {u : 𝓢'(E, F)}
    (hu : IsBeppoLevi 2 u) (h0 : beppoLeviSeminormSq hu = 0) (v w : E) : ∂_{v} (∂_{w} u) = 0 := by
  rw [← iteratedLineDerivOp_two]; exact (beppoLeviSeminormSq_eq_zero_iff hu).1 h0 ![v, w]
end Normed

/-! ### 5. Beppo–Levi Inner Product and Cauchy–Schwarz (`\label{thm:fs-bl-inner}`) -/
section InnerProduct
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]
private def finTwoEquiv (ι : Type*) : (Fin 2 → ι) ≃ ι × ι :=
  ⟨fun σ ↦ (σ 0, σ 1), fun p ↦ ![p.1, p.2],
    fun σ ↦ by ext k; fin_cases k <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- The Beppo–Levi sesquilinear inner product `⟪u, v⟫_{BL_h}` on `BL_h(E, F)`. -/
def beppoLeviInner {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u) (hv : IsBeppoLevi h v) : ℂ :=
  ∑ σ : Fin h → Fin (Module.finrank ℝ E),
    ⟪beppoLeviDirectionalLp hu (fun k ↦ stdOrthonormalBasis ℝ E (σ k)),
      beppoLeviDirectionalLp hv (fun k ↦ stdOrthonormalBasis ℝ E (σ k))⟫_ℂ

/-- Definitional equality for `MeasureTheory.beppoLeviInner`. -/
theorem beppoLeviInner_def {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : beppoLeviInner hu hv = ∑ σ : Fin h → Fin (Module.finrank ℝ E),
      ⟪beppoLeviDirectionalLp hu (fun k ↦ stdOrthonormalBasis ℝ E (σ k)),
        beppoLeviDirectionalLp hv (fun k ↦ stdOrthonormalBasis ℝ E (σ k))⟫_ℂ := by rfl

/-- Diagonal identity `⟪u, u⟫_{BL_h} = |u|_{BL_h}²`. -/
theorem beppoLeviInner_self {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviInner hu hu = (beppoLeviSeminormSq hu : ℂ) := by
  simp [beppoLeviInner_def, beppoLeviSeminormSq_def, inner_self_eq_norm_sq_to_K]

private lemma inner_sum_basis_eq {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) :
    (∑ σ : Fin h → ι₁, ⟪beppoLeviDirectionalLp hu (fun k ↦ b₁ (σ k)),
        beppoLeviDirectionalLp hv (fun k ↦ b₁ (σ k))⟫_ℂ) =
      ∑ τ : Fin h → ι₂, ⟪beppoLeviDirectionalLp hu (fun k ↦ b₂ (τ k)),
        beppoLeviDirectionalLp hv (fun k ↦ b₂ (τ k))⟫_ℂ := by
  classical
  have hpar (τ₁ τ₂ : Fin h → ι₂) : (∑ σ : Fin h → ι₁, ∏ k : Fin h, ((⟪b₁ (σ k), b₂ (τ₁ k)⟫_ℝ *
      ⟪b₁ (σ k), b₂ (τ₂ k)⟫_ℝ : ℝ) : ℂ)) = if τ₁ = τ₂ then 1 else 0 := by
    rw [← Fintype.prod_sum (fun k i ↦ ((⟪b₁ i, b₂ (τ₁ k)⟫_ℝ * ⟪b₁ i, b₂ (τ₂ k)⟫_ℝ : ℝ) : ℂ))]
    simp_rw [← Complex.ofReal_sum, show ∀ k : Fin h, ∑ i : ι₁, ⟪b₁ i, b₂ (τ₁ k)⟫_ℝ *
        ⟪b₁ i, b₂ (τ₂ k)⟫_ℝ = ⟪b₂ (τ₁ k), b₂ (τ₂ k)⟫_ℝ from fun k ↦ by
      simpa [real_inner_comm] using b₁.sum_inner_mul_inner (b₂ (τ₁ k)) (b₂ (τ₂ k)),
      b₂.inner_eq_ite]
    split_ifs with heq
    · subst heq; simp
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 heq
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
  conv_lhs => arg 2; ext σ; rw [beppoLeviDirectionalLp_eq_sum_basis hu b₂,
    beppoLeviDirectionalLp_eq_sum_basis hv b₂]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_prod,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Finset.prod_mul_distrib,
    ← Complex.ofReal_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext τ₁; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hpar]; simp

/-- **Orthonormal-basis invariance of `beppoLeviInner`.** -/
theorem beppoLeviInner_eq_sum_basis {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    beppoLeviInner hu hv = ∑ σ : Fin h → ι, ⟪beppoLeviDirectionalLp hu (fun k ↦ b (σ k)),
      beppoLeviDirectionalLp hv (fun k ↦ b (σ k))⟫_ℂ :=
  inner_sum_basis_eq hu hv (stdOrthonormalBasis ℝ E) b

/-- **Orthonormal-basis invariance of `beppoLeviSeminormSq`.** -/
theorem beppoLeviSeminormSq_eq_sum_basis {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) : beppoLeviSeminormSq hu =
      ∑ σ : Fin h → ι, ‖beppoLeviDirectionalLp hu (fun k ↦ b (σ k))‖ ^ 2 :=
  Complex.ofReal_injective <| by simp [← beppoLeviInner_self hu,
    beppoLeviInner_eq_sum_basis hu hu b, inner_self_eq_norm_sq_to_K]

/-- **Multinomial multi-index formula** for `beppoLeviSeminormSq` along any basis. -/
theorem beppoLeviSeminormSq_eq_sum_multiindex {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) :
    beppoLeviSeminormSq hu = ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset ι) h).attach,
      ((h.factorial : ℝ) / ∏ i : ι, ((α.1 i).factorial : ℝ)) * ‖beppoLeviDirectionalLp hu
        (dirOfMultiIndex b α.1 (Finset.mem_piAntidiag.1 α.2).1)‖ ^ 2 :=
  (beppoLeviSeminormSq_eq_sum_basis hu b).trans (sum_norm_sq_basis_eq_sum_multiindex hu b)

/-- Pair-indexed formula for the order-`2` Beppo–Levi squared seminorm. -/
theorem beppoLeviSeminormSq_two_eq_sum_pairs {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) : beppoLeviSeminormSq hu =
      ∑ i : ι, ∑ j : ι, ‖beppoLeviDirectionalLp hu ![b i, b j]‖ ^ 2 := by
  rw [beppoLeviSeminormSq_eq_sum_basis hu b, Fintype.sum_equiv (finTwoEquiv ι) _ (fun p ↦
    ‖beppoLeviDirectionalLp hu ![b p.1, b p.2]‖ ^ 2) fun _ ↦ congrArg (‖·‖ ^ 2) (congrArg
    (beppoLeviDirectionalLp hu) (by ext k; fin_cases k <;> rfl)), Fintype.sum_prod_type]

/-- Ordered-pair formula for the order-`2` Beppo–Levi squared seminorm. -/
theorem beppoLeviSeminormSq_two_eq {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ E) :
    beppoLeviSeminormSq hu = ∑ i : ι, ‖beppoLeviDirectionalLp hu ![b i, b i]‖ ^ 2 +
      2 * ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
        ‖beppoLeviDirectionalLp hu ![b i, b j]‖ ^ 2 := by
  rw [beppoLeviSeminormSq_two_eq_sum_pairs hu b]
  let f (i j : ι) : ℝ := ‖beppoLeviDirectionalLp hu ![b i, b j]‖ ^ 2
  have hsym (i j : ι) : f j i = f i j := by
    dsimp [f]; rw [show ![b j, b i] = ![b i, b j] ∘ Equiv.swap 0 1 from by
      ext k; fin_cases k <;> rfl, beppoLeviDirectionalLp_perm]
  have hsplit (i : ι) : ∑ j : ι, f i j = f i i + (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
      ∑ j ∈ Finset.univ.filter (· < i), f i j := by
    rw [← Finset.add_sum_erase _ (f i) (Finset.mem_univ i),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (i < ·), add_assoc,
      Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
    congr 1; congr 1; refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨⟨hj, _⟩, hlt⟩ ↦ ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.1 hlt) hj⟩,
      fun ⟨_, hlt⟩ ↦ ⟨⟨hlt.ne, Finset.mem_univ _⟩, not_lt.2 hlt.le⟩⟩
  change (∑ i : ι, ∑ j : ι, f i j) = _; simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show (∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), f i j from by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; simp [hsym]]; ring

/-- Conjugate symmetry of `beppoLeviInner`. -/
theorem beppoLeviInner_conj_symm {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : star (beppoLeviInner hu hv) = beppoLeviInner hv hu := by
  simp_rw [beppoLeviInner_def, star_sum, Complex.star_def, inner_conj_symm]

/-- Left vanishing of `beppoLeviInner` at `0`. -/
@[simp] theorem beppoLeviInner_zero_left {h : ℕ} {v : 𝓢'(E, F)} (hv : IsBeppoLevi h v) :
    beppoLeviInner (isBeppoLevi_zero h) hv = 0 := by simp [beppoLeviInner_def]

/-- Right vanishing of `beppoLeviInner` at `0`. -/
@[simp] theorem beppoLeviInner_zero_right {h : ℕ} {u : 𝓢'(E, F)} (hu : IsBeppoLevi h u) :
    beppoLeviInner hu (isBeppoLevi_zero h) = 0 := by simp [beppoLeviInner_def]

/-- Left additivity of `beppoLeviInner`. -/
theorem beppoLeviInner_add_left {h : ℕ} {u₁ u₂ v : 𝓢'(E, F)} (hu₁ : IsBeppoLevi h u₁)
    (hu₂ : IsBeppoLevi h u₂) (hv : IsBeppoLevi h v) : beppoLeviInner (hu₁.add hu₂) hv =
      beppoLeviInner hu₁ hv + beppoLeviInner hu₂ hv := by
  simp_rw [beppoLeviInner_def, beppoLeviDirectionalLp_add hu₁ hu₂, inner_add_left,
    Finset.sum_add_distrib]

/-- Right additivity of `beppoLeviInner`. -/
theorem beppoLeviInner_add_right {h : ℕ} {u v₁ v₂ : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv₁ : IsBeppoLevi h v₁) (hv₂ : IsBeppoLevi h v₂) : beppoLeviInner hu (hv₁.add hv₂) =
      beppoLeviInner hu hv₁ + beppoLeviInner hu hv₂ := by
  simp_rw [beppoLeviInner_def, beppoLeviDirectionalLp_add hv₁ hv₂, inner_add_right,
    Finset.sum_add_distrib]

/-- Left negation compatibility of `beppoLeviInner`. -/
theorem beppoLeviInner_neg_left {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : beppoLeviInner hu.neg hv = -beppoLeviInner hu hv := by
  simp [beppoLeviInner_def, beppoLeviDirectionalLp_neg hu, Finset.sum_neg_distrib]

/-- Right negation compatibility of `beppoLeviInner`. -/
theorem beppoLeviInner_neg_right {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : beppoLeviInner hu hv.neg = -beppoLeviInner hu hv := by
  simp [beppoLeviInner_def, beppoLeviDirectionalLp_neg hv, Finset.sum_neg_distrib]

/-- Left conjugate-`ℂ`-linearity of `beppoLeviInner`. -/
theorem beppoLeviInner_smul_left {h : ℕ} (c : ℂ) {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : beppoLeviInner (hu.smul c) hv = star c * beppoLeviInner hu hv := by
  simp_rw [beppoLeviInner_def, beppoLeviDirectionalLp_smul c hu, inner_smul_left,
    starRingEnd_apply, Finset.mul_sum]

/-- Right `ℂ`-linearity of `beppoLeviInner`. -/
theorem beppoLeviInner_smul_right {h : ℕ} (c : ℂ) {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : beppoLeviInner hu (hv.smul c) = c * beppoLeviInner hu hv := by
  simp_rw [beppoLeviInner_def, beppoLeviDirectionalLp_smul c hv, inner_smul_right,
    Finset.mul_sum]

/-- Polarization / quadratic expansion of the squared Beppo–Levi seminorm. -/
theorem beppoLeviSeminormSq_add {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) : beppoLeviSeminormSq (hu.add hv) =
      beppoLeviSeminormSq hu + 2 * (beppoLeviInner hu hv).re + beppoLeviSeminormSq hv := by
  refine Complex.ofReal_injective ?_
  have hre := Complex.add_conj (beppoLeviInner hu hv)
  rw [← beppoLeviInner_self (hu.add hv), beppoLeviInner_add_left hu hv (hu.add hv),
    beppoLeviInner_add_right hu hu hv, beppoLeviInner_add_right hv hu hv, beppoLeviInner_self,
    beppoLeviInner_self, ← beppoLeviInner_conj_symm hu hv, Complex.star_def]
  push_cast at hre ⊢; linear_combination hre

/-- **Cauchy–Schwarz inequality** for the Beppo–Levi inner product and seminorm. -/
theorem norm_beppoLeviInner_le {h : ℕ} {u v : 𝓢'(E, F)} (hu : IsBeppoLevi h u)
    (hv : IsBeppoLevi h v) :
    ‖beppoLeviInner hu hv‖ ≤ beppoLeviSeminorm hu * beppoLeviSeminorm hv := by
  refine ((beppoLeviInner_def hu hv ▸ norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
    norm_inner_le_norm _ _)).trans (le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (beppoLeviSeminorm_nonneg hu) (beppoLeviSeminorm_nonneg hv)) ?_)
  rw [mul_pow, beppoLeviSeminorm_sq, beppoLeviSeminorm_sq, beppoLeviSeminormSq_def hu,
    beppoLeviSeminormSq_def hv]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-! ### 6. Order-2 Plancherel Hessian-Multiplier Theorem (`\label{thm:fs-bl-plancherel}`) -/
private lemma ae_ne_zero_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) :
    ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  compl_mem_ae_iff.2 (measure_singleton (0 : E))

omit [CompleteSpace F] in
private lemma locallyIntegrable_lp_smul {g : E → ℂ} (hg : Continuous g)
    (u' : Lp F 2 (volume : Measure E)) :
    LocallyIntegrable (fun x ↦ g x • u' x) (volume : Measure E) := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hf := (Lp.memLp u').locallyIntegrable (by norm_num)
  refine ((hf.integrableOn_isCompact hK).norm.const_mul C).mono'
    (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

/-- **Order-2 Hessian Fourier-multiplier identity on `BL_2(E, F)`**:
`∂_{v} ∂_{w} u = T_{m_{v,w}} (Δ u)` in `L²(E; F)`. -/
theorem beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM {u : 𝓢'(E, F)}
    (hu : IsBeppoLevi 2 u) (v w : E) : beppoLeviDirectionalLp hu ![v, w] =
      Lp.fourierMultiplierCLM F (TauCeti.hessianSymbolLp v w) (beppoLeviLaplacianLp hu) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.1 hdim
    rw [Subsingleton.elim v 0, Subsingleton.elim w 0, beppoLeviDirectionalLp_unique (g := 0) hu
      (by rw [iteratedLineDerivOp_two]; simp), show TauCeti.hessianSymbolLp (0 : E) 0 = 0 from
      Lp.ext <| by
        filter_upwards [TauCeti.coeFn_hessianSymbolLp (0 : E) 0,
          Lp.coeFn_zero ℂ ∞ volume] with ξ hξ h0
        rw [hξ, h0]; simp [TauCeti.hessianSymbol_apply],
      Lp.fourierMultiplierCLM_zero, zero_apply]
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
  set g := beppoLeviDirectionalLp hu ![v, w]; set W := beppoLeviLaplacianLp hu
  have hΔ_comm : Δ (g : 𝓢'(E, F)) = ∂_{v} (∂_{w} (W : 𝓢'(E, F))) := by
    let b := stdOrthonormalBasis ℝ E
    rw [toTemperedDistribution_beppoLeviDirectionalLp, iteratedLineDerivOp_two,
      toTemperedDistribution_beppoLeviLaplacianLp]
    simp_rw [TemperedDistribution.laplacian_eq_sum b, LineDeriv.lineDerivOp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    iterate 2 rw [TemperedDistribution.lineDerivOp_comm _ (b i) v]
    iterate 2 rw [TemperedDistribution.lineDerivOp_comm _ (b i) w]
  let q₁ : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)
  let q₂ : E → ℂ := fun ξ ↦ ((⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ : ℝ) : ℂ)
  have hsmul : TemperedDistribution.smulLeftCLM F q₁ ((𝓕 g : Lp F 2 volume) : 𝓢'(E, F)) =
      TemperedDistribution.smulLeftCLM F q₂ ((𝓕 W : Lp F 2 volume) : 𝓢'(E, F)) := by
    have hF := congrArg 𝓕 hΔ_comm
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, RCLike.real_smul_eq_coe_smul
      (K := ℂ), FourierTransform.fourier_smul, TemperedDistribution.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_lineDerivOp_eq,
      map_smul, smul_smul, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop)
      (by fun_prop), Lp.fourier_toTemperedDistribution_eq] at hF
    dsimp only [q₁, q₂]; push_cast at hF ⊢
    rw [show (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) =
      -(2 * (Real.pi : ℂ)) ^ 2 by
        linear_combination (2 * (Real.pi : ℂ)) ^ 2 * Complex.I_sq] at hF
    exact (smul_right_injective _ (neg_ne_zero.2 <| pow_ne_zero 2 <|
      mul_ne_zero two_ne_zero <| Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hF).trans
      (by congr 2; ext ξ; simp [mul_comm])
  let H : E → F := fun ξ ↦ q₁ ξ • (𝓕 g : Lp F 2 volume) ξ - q₂ ξ • (𝓕 W : Lp F 2 volume) ξ
  have hae_H : ∀ᵐ ξ ∂(volume : Measure E), H ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrable_lp_smul (by fun_prop) (𝓕 g)).sub
        (locallyIntegrable_lp_smul (by fun_prop) (𝓕 W))) fun ψ _ hψc ↦ ?_
    have hφc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
    let φ : 𝓢(E, ℂ) := hφc.toSchwartzMap (by fun_prop)
    have heq := congrArg (fun T : 𝓢'(E, F) ↦ T φ) hsmul
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply (g := q₁) (by fun_prop),
      Lp.smulLeftCLM_toTemperedDistribution_apply (g := q₂) (by fun_prop)] at heq
    have hint (q : E → ℂ) (hq : Continuous q) (u' : Lp F 2 volume) :
        Integrable (fun ξ ↦ φ ξ • q ξ • u' ξ) volume :=
      (locallyIntegrable_lp_smul hq u').integrable_smul_left_of_hasCompactSupport
        (by fun_prop) hφc
    rw [show (∫ ξ, ψ ξ • H ξ) = ∫ ξ, (φ ξ • q₁ ξ • (𝓕 g : Lp F 2 volume) ξ -
        φ ξ • q₂ ξ • (𝓕 W : Lp F 2 volume) ξ) from
      integral_congr_ae (.of_forall fun ξ ↦ by simp [H, φ, Complex.coe_smul, smul_sub]),
      integral_sub (hint _ (by fun_prop) _) (hint _ (by fun_prop) _), heq, sub_self]
  have hae_Fg : 𝓕 g = (TauCeti.hessianSymbolLp v w • 𝓕 W : Lp F 2 volume) := Lp.ext <| by
    filter_upwards [hae_H, ae_ne_zero_of_finrank_pos hpos, TauCeti.coeFn_hessianSymbolLp v w,
      Lp.coeFn_lpSMul (r := 2) (TauCeti.hessianSymbolLp v w) (𝓕 W)] with ξ hH hξ hsym hsm
    have hn : q₁ ξ ≠ 0 := by dsimp [q₁]; exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    have hd := congrArg ((q₁ ξ)⁻¹ • ·) (sub_eq_zero.1 hH)
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_smul] at hd
    rw [hd, hsm, Pi.smul_apply', hsym, TauCeti.hessianSymbol_apply]
    congr 1; dsimp only [q₁, q₂]; push_cast; ring
  exact (Lp.fourierTransformₗᵢ E F).injective
    (hae_Fg.trans (Lp.fourier_fourierMultiplierCLM (TauCeti.hessianSymbolLp v w) W).symm)

/-- **Plancherel inner-product identity at order `2`**: `⟪u, v⟫_{BL_2} = ⟪Δ u, Δ v⟫_{L²}`. -/
theorem beppoLeviInner_two_eq_inner_laplacian {u v : 𝓢'(E, F)}
    (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) :
    beppoLeviInner hu hv = ⟪beppoLeviLaplacianLp hu, beppoLeviLaplacianLp hv⟫_ℂ := by
  by_cases hdim : Module.finrank ℝ E = 0
  · rw [beppoLeviInner_def hu hv, Finset.sum_eq_zero fun σ _ ↦ Fin.elim0 (hdim ▸ σ 0),
      beppoLeviLaplacianLp_def hu, Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hdim ▸ i),
      inner_zero_left]
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
  let b := stdOrthonormalBasis ℝ E; let Wu := beppoLeviLaplacianLp hu
  let Wv := beppoLeviLaplacianLp hv
  rw [beppoLeviInner_eq_sum_basis hu hv b, Fintype.sum_equiv (finTwoEquiv _) _ (fun p ↦
    ⟪beppoLeviDirectionalLp hu ![b p.1, b p.2], beppoLeviDirectionalLp hv ![b p.1, b p.2]⟫_ℂ)
    fun _ ↦ by congr 2 <;> ext k <;> fin_cases k <;> rfl, Fintype.sum_prod_type]
  let hs i j := TauCeti.hessianSymbolLp (b i) (b j)
  let hsp i j ξ := TauCeti.hessianSymbol (b i) (b i) ξ * TauCeti.hessianSymbol (b j) (b j) ξ
  have hae (i j) : (fun ξ ↦ ⟪(hs i j • 𝓕 Wu : Lp F 2 volume) ξ, (hs i j • 𝓕 Wv : Lp F 2 volume)
      ξ⟫_ℂ) =ᵐ[volume] fun ξ ↦ hsp i j ξ * ⟪(𝓕 Wu : Lp F 2 volume) ξ,
        (𝓕 Wv : Lp F 2 volume) ξ⟫_ℂ := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hs i j) (𝓕 Wu), Lp.coeFn_lpSMul (r := 2) (hs i j)
      (𝓕 Wv), TauCeti.coeFn_hessianSymbolLp (b i) (b j)] with ξ h1 h2 h3
    rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, inner_smul_left, inner_smul_right,
      starRingEnd_apply]
    dsimp [hsp]; simp [TauCeti.hessianSymbol_apply]; ring
  have hterm (i j) : ⟪beppoLeviDirectionalLp hu ![b i, b j],
      beppoLeviDirectionalLp hv ![b i, b j]⟫_ℂ =
        ∫ ξ, hsp i j ξ * ⟪(𝓕 Wu : Lp F 2 volume) ξ, (𝓕 Wv : Lp F 2 volume) ξ⟫_ℂ := by
    rw [beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM hu,
      beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM hv, ← Lp.inner_fourier_eq,
      Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM, L2.inner_def]
    exact integral_congr_ae (hae i j)
  have hint (i j) := (L2.integrable_inner (𝕜 := ℂ) (hs i j • 𝓕 Wu : Lp F 2 volume)
    (hs i j • 𝓕 Wv : Lp F 2 volume)).congr (hae i j)
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j, ← Lp.inner_fourier_eq Wu Wv, L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [ae_ne_zero_of_finrank_pos hpos] with ξ hξ
  simp_rw [← Finset.sum_mul, show (∑ i, ∑ j, hsp i j ξ) = 1 from by
    rw [← Finset.sum_mul_sum, TauCeti.sum_hessianSymbol_self b hξ, one_mul], one_mul]

/-- **Plancherel energy identity at order `2`**: `|u|_{BL_2}² = ‖Δ u‖_{L²}²`. -/
theorem beppoLeviSeminormSq_two_eq_norm_laplacian_sq {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    beppoLeviSeminormSq hu = ‖beppoLeviLaplacianLp hu‖ ^ 2 :=
  Complex.ofReal_injective (by rw [← beppoLeviInner_self hu,
    beppoLeviInner_two_eq_inner_laplacian, inner_self_eq_norm_sq_to_K]; simp)

/-- **Plancherel seminorm identity at order `2`**: `|u|_{BL_2} = ‖Δ u‖_{L²}`. -/
theorem beppoLeviSeminorm_two_eq_norm_laplacian {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    beppoLeviSeminorm hu = ‖beppoLeviLaplacianLp hu‖ := by
  simp [beppoLeviSeminorm_def, beppoLeviSeminormSq_two_eq_norm_laplacian_sq hu]

/-- **Calderón–Zygmund `L²` Hessian bound on `BL_2(E, F)`**:
`‖∂_{v} ∂_{w} u‖_{L²} ≤ ‖v‖ ‖w‖ ‖Δ u‖_{L²}`. -/
theorem norm_beppoLeviDirectionalLp_two_le {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) (v w : E) :
    ‖beppoLeviDirectionalLp hu ![v, w]‖ ≤ ‖v‖ * ‖w‖ * ‖beppoLeviLaplacianLp hu‖ :=
  (beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM hu v w ▸
    (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (TauCeti.norm_hessianSymbolLp_le v w) (norm_nonneg _)))

/-- Vanishing of `|u|_{BL_2}²` is equivalent to `Δ u = 0` in `L²(E; F)`. -/
theorem beppoLeviSeminormSq_two_eq_zero_iff_laplacian {u : 𝓢'(E, F)} (hu : IsBeppoLevi 2 u) :
    beppoLeviSeminormSq hu = 0 ↔ beppoLeviLaplacianLp hu = 0 := by
  simp [beppoLeviSeminormSq_two_eq_norm_laplacian_sq hu]

/-- Vanishing of the `L²` weak Laplacian forces all second directional derivatives of `u` to vanish.
-/
theorem lineDerivOp_lineDerivOp_eq_zero_of_beppoLeviLaplacianLp_eq_zero {u : 𝓢'(E, F)}
    (hu : IsBeppoLevi 2 u) (hΔ : beppoLeviLaplacianLp hu = 0) (v w : E) : ∂_{v} (∂_{w} u) = 0 :=
  lineDerivOp_lineDerivOp_eq_zero_of_beppoLeviSeminormSq_eq_zero hu
    ((beppoLeviSeminormSq_two_eq_zero_iff_laplacian hu).2 hΔ) v w
end InnerProduct

/-! ### 7. Vanishing and Non-Vacuity Witnesses (`\label{rem:fs-bl-witnesses}`) -/
section Witnesses
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
omit [CompleteSpace F] in
private lemma lineDerivOp_toTemperedDistribution_of_fderiv {f g : E → F}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) (v : E)
    (hdiff : Differentiable ℝ f) (hderiv : ∀ x, fderiv ℝ f x v = g x) :
    ∂_{v} (hf.toTemperedDistribution (volume : Measure E)) =
      hg.toTemperedDistribution (volume : Measure E) := by
  ext φ; simp only [TemperedDistribution.lineDerivOp_apply_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply, neg_apply, neg_smul, integral_neg]
  let B : ℂ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := B)
    (by simpa [B, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (SchwartzMap.bilinLeftCLM B hf (∂_{v} φ)).integrable (μ := volume))
    (by simpa [B, hderiv] using (SchwartzMap.bilinLeftCLM B hg φ).integrable (μ := volume))
    (by simpa [B] using (SchwartzMap.bilinLeftCLM B hf φ).integrable (μ := volume))
    (fun _ _ ↦ φ.differentiableAt) (fun _ _ ↦ hdiff.differentiableAt)
  simpa only [B, ContinuousLinearMap.lsmul_apply, hderiv,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv] using hibp.symm

omit [CompleteSpace F] in
private lemma iteratedLineDerivOp_const_eq_zero {n : ℕ} (c : F) (m : Fin (n + 1) → E) :
    ∂^{m} ((Function.HasTemperateGrowth.const c).toTemperedDistribution
      (volume : Measure E)) = 0 := by
  rw [LineDeriv.iteratedLineDerivOp_succ_right, lineDerivOp_toTemperedDistribution_of_fderiv _
    (Function.HasTemperateGrowth.const 0) _ (differentiable_const c) fun _ ↦ by simp,
    show (Function.HasTemperateGrowth.const (0 : F)).toTemperedDistribution
      (volume : Measure E) = 0 from by ext φ; simp, LineDeriv.iteratedLineDerivOp_zero]

omit [CompleteSpace F] in
private lemma iteratedLineDerivOp_clm_eq_zero {n : ℕ} (L : E →L[ℝ] F) (m : Fin (n + 2) → E) :
    ∂^{m} (L.hasTemperateGrowth.toTemperedDistribution (volume : Measure E)) = 0 := by
  rw [LineDeriv.iteratedLineDerivOp_succ_right, lineDerivOp_toTemperedDistribution_of_fderiv _
    (Function.HasTemperateGrowth.const (L (m (Fin.last (n + 1))))) _ L.differentiable
    fun _ ↦ by simp [L.hasFDerivAt.fderiv]]; exact iteratedLineDerivOp_const_eq_zero _ _

/-- Every constant tempered distribution belongs to `BL_h(E, F)` for `h ≥ 1`. -/
theorem isBeppoLevi_const {h : ℕ} (hh : 1 ≤ h) (c : F) : IsBeppoLevi h
    ((Function.HasTemperateGrowth.const c).toTemperedDistribution (volume : Measure E)) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact isBeppoLevi_of_iteratedLineDerivOp_eq_zero (iteratedLineDerivOp_const_eq_zero c)

/-- The squared `BL_h` seminorm of every constant tempered distribution vanishes for `h ≥ 1`. -/
theorem beppoLeviSeminormSq_const {h : ℕ} (hh : 1 ≤ h) (c : F) :
    beppoLeviSeminormSq (isBeppoLevi_const (E := E) hh c) = 0 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact (beppoLeviSeminormSq_eq_zero_iff _).2 (iteratedLineDerivOp_const_eq_zero c)

/-- Every continuous `ℝ`-linear map `L : E →L[ℝ] F` belongs to `BL_h(E, F)` for `h ≥ 2`. -/
theorem isBeppoLevi_continuousLinearMap {h : ℕ} (hh : 2 ≤ h) (L : E →L[ℝ] F) :
    IsBeppoLevi h (L.hasTemperateGrowth.toTemperedDistribution (volume : Measure E)) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact isBeppoLevi_of_iteratedLineDerivOp_eq_zero (iteratedLineDerivOp_clm_eq_zero L)

/-- The squared `BL_h` seminorm of every continuous `ℝ`-linear map vanishes for `h ≥ 2`. -/
theorem beppoLeviSeminormSq_continuousLinearMap {h : ℕ} (hh : 2 ≤ h) (L : E →L[ℝ] F) :
    beppoLeviSeminormSq (isBeppoLevi_continuousLinearMap hh L) = 0 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact (beppoLeviSeminormSq_eq_zero_iff _).2 (iteratedLineDerivOp_clm_eq_zero L)

/-- **Nonzero affine/linear witness with vanishing `BL_2` seminorm**: `x ↦ (x : ℂ)` on `ℝ` is
nonzero in `𝓢'(ℝ, ℂ)`, belongs to `BL_2(ℝ, ℂ)`, and satisfies `|u|_{BL_2}² = 0`. -/
theorem exists_nonzero_linear_isBeppoLevi_two_seminormSq_zero :
    ∃ u : 𝓢'(ℝ, ℂ), u ≠ 0 ∧ ∃ hu : IsBeppoLevi 2 u, beppoLeviSeminormSq hu = 0 := by
  let L : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
    (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))
  have hint (x : ℝ) : φ x • L x = ((x ^ 2 * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
    simp only [φ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
      (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth), SchwartzMap.gaussian_apply, L,
      Complex.ofRealCLM_apply, smul_eq_mul, Real.norm_eq_abs]
    push_cast; rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  have hpos : 0 < ∫ x : ℝ, x ^ 2 * Real.exp (-Real.pi * x ^ 2) :=
    integral_pos_of_integrable_nonneg_ne_zero (by fun_prop)
      (((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ))
        L.hasTemperateGrowth φ).integrable (μ := volume)).re.congr (.of_forall fun x ↦ by
          have h1 := congrArg Complex.re (hint x)
          rw [Complex.ofReal_re] at h1; simpa [SchwartzMap.bilinLeftCLM_apply] using h1))
      (fun _ ↦ by positivity) (x := 1) (by positivity)
  refine ⟨L.hasTemperateGrowth.toTemperedDistribution volume, fun h0 ↦ hpos.ne' ?_,
    isBeppoLevi_continuousLinearMap (le_refl 2) L,
    beppoLeviSeminormSq_continuousLinearMap (le_refl 2) L⟩
  rw [← Complex.ofReal_eq_zero, ← integral_complex_ofReal]
  exact (integral_congr_ae (.of_forall hint)).symm.trans (by
    simpa [Function.HasTemperateGrowth.toTemperedDistribution_apply] using
      congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T φ) h0)

/-- **Positive non-vacuity witness**: on any positive-dimensional `E`, the Gaussian
`g(x) = exp(-π ‖x‖²)` lies in `BL_2(E, ℂ)` with strictly positive squared seminorm. -/
theorem exists_schwartz_isBeppoLevi_two_pos (hdim : 0 < Module.finrank ℝ E) : ∃ g : 𝓢(E, ℂ),
    (∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) ∧
      ∃ hg : IsBeppoLevi 2 (g : 𝓢'(E, ℂ)), 0 < beppoLeviSeminormSq hg := by
  let g : 𝓢(E, ℂ) :=
    SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  refine ⟨g, fun x ↦ by simp [g], isBeppoLevi_schwartz 2 g,
    lt_of_le_of_ne (beppoLeviSeminormSq_nonneg _) fun h0 ↦ ?_⟩
  let e : E := stdOrthonormalBasis ℝ E ⟨0, hdim⟩
  have hlp0 : ((∂_{e} (∂_{e} g)).toLp 2 : Lp ℂ 2 (volume : Measure E)) = 0 :=
    toTemperedDistribution_injective (by
      rw [Lp.toTemperedDistribution_toLp_eq, ← iteratedLineDerivOp_two,
        ← iteratedLineDerivOp_toTemperedDistribution, iteratedLineDerivOp_two,
        lineDerivOp_lineDerivOp_eq_zero_of_beppoLeviSeminormSq_eq_zero _ h0.symm e e,
        Lp.toTemperedDistribution_zero])
  have hF0 : 𝓕 (∂_{e} (∂_{e} g)) e = 0 := by
    rw [show (∂_{e} (∂_{e} g) : 𝓢(E, ℂ)) = 0 from by
      ext x; exact congrFun (((∂_{e} (∂_{e} g)).continuous.ae_eq_iff_eq (volume : Measure E)
        continuous_zero).1 (((∂_{e} (∂_{e} g)).coeFn_toLp 2).symm.trans
          (hlp0 ▸ Lp.coeFn_zero ℂ 2 volume))) x, FourierTransform.fourier_zero]; rfl
  have hn : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, hdim⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply,
    show (𝓕 g : 𝓢(E, ℂ)) e = (𝓕⁻ g : 𝓢(E, ℂ)) (-e) from by
      simpa using (SchwartzMap.fourierInv_apply_eq_fourier_neg g (-e)).symm,
    SchwartzMap.fourierInv_gaussian,
    show ⟪e, e⟫_ℝ = 1 from by rw [real_inner_self_eq_norm_sq, hn, one_pow]] at hF0
  simp only [mul_one, norm_neg, hn, div_self hpi, Complex.one_cpow, one_mul] at hF0
  exact (mul_eq_zero.1 hF0).elim (fun hcoef ↦ (neg_ne_zero.2 <| pow_ne_zero 2 <|
    mul_ne_zero two_ne_zero hpi) (by simp at hcoef)) (Complex.exp_ne_zero _)

/-- **Positive planar Gaussian witness**: on `EuclideanSpace ℝ (Fin 2)`, the Gaussian
`g(x) = exp(-π ‖x‖²)` lies in `BL_2` with strictly positive squared seminorm. -/
theorem exists_schwartz_isBeppoLevi_two_pos_finTwo : ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
    (∀ x, g x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℝ))) ∧
      ∃ hg : IsBeppoLevi 2 (g : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)), 0 < beppoLeviSeminormSq hg :=
  exists_schwartz_isBeppoLevi_two_pos (E := EuclideanSpace ℝ (Fin 2)) (by simp)
end Witnesses
end MeasureTheory
