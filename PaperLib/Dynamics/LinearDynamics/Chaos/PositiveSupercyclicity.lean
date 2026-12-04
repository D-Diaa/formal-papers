module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Supercyclicity
public import PaperLib.Dynamics.LinearDynamics.Cyclicity
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Topological Cyclicity and the León-Saavedra--Müller Positive Supercyclicity Theorem

This module develops polynomial-orbit characterizations of topological cyclicity, Banach-transpose
eigenvalue-free characterizations of dense polynomial images, Birkhoff's cyclic transitivity
theorem, and the León-Saavedra--Müller Positive Supercyclicity Theorem on complex normed spaces,
building on `Dynamics.IsCyclicVector` and `Dynamics.IsCyclic` from
`PaperLib.Dynamics.LinearDynamics.Cyclicity`.

## Main declarations

- `Dynamics.isCyclicVector_iff_dense_aeval`, `Dynamics.isGδ_cyclicVectors`: polynomial-orbit
  characterization and $G_\delta$ regularity of cyclic vectors.
- `Dynamics.denseRange_iff_ker_precomp_eq_bot`,
  `Dynamics.denseRange_sub_smul_iff_not_hasEigenvalue_precomp`,
  `Dynamics.denseRange_aeval_of_forall_not_hasEigenvalue_precomp`: Banach-transpose kernel and
  point-spectrum characterizations of dense operator and polynomial range.
- `Dynamics.IsCyclic.residual_cyclicVectors`, `Dynamics.IsCyclic.dense_cyclicVectors`,
  `Dynamics.isCyclic_iff_exists_aeval_inter_nonempty`: cyclic Birkhoff transitivity theorem.
- `Dynamics.isSupercyclicVector_iff_dense_pos_orbit`: León-Saavedra--Müller Positive Supercyclicity
  Theorem.
-/

public section

namespace Dynamics

/-! ### Section 1: Polynomial Cyclic Orbits, Dual Eigenvalues, and Birkhoff Cyclic Transitivity -/

section TopologicalCyclicity

variable {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

private lemma span_range_pow_eq_range_aeval [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
    (T : X →L[𝕜] X) (x : X) :
    (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X) =
      Set.range fun P : Polynomial 𝕜 ↦ (Polynomial.aeval T P) x := by
  let φ : Polynomial 𝕜 →ₗ[𝕜] X :=
    { toFun := fun P ↦ (Polynomial.aeval T P) x
      map_add' := fun P Q ↦ by simp [map_add]
      map_smul' := fun c P ↦ by simp }
  change (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) : Set X) = (LinearMap.range φ : Set X)
  congr 1
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨n, rfl⟩; exact ⟨Polynomial.X ^ n, by simp [φ]⟩
  · rintro _ ⟨P, rfl⟩
    refine Polynomial.induction_on' P (fun _ _ hp hq ↦ by rw [map_add]; exact add_mem hp hq)
      fun n a ↦ ?_
    have hmon : φ (Polynomial.monomial n a) = a • (T ^ n) x := by
      simp [φ, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [hmon]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)

/-- Polynomial-evaluation characterization of `Dynamics.IsCyclicVector`: $x$ is cyclic for $T$ if
and only if $\{(P(T))(x) \mid P \in \mathbb{K}[X]\}$ is dense in $X$. -/
theorem isCyclicVector_iff_dense_aeval [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
    {T : X →L[𝕜] X} {x : X} :
    IsCyclicVector T x ↔ Dense (Set.range fun P : Polynomial 𝕜 ↦ (Polynomial.aeval T P) x) := by
  rw [isCyclicVector_iff, span_range_pow_eq_range_aeval]

/-- On a second-countable topological module $X$ with continuous group operations and scalar
multiplications, the set of cyclic vectors of $T : X \to_L[\mathbb{K}] X$ is $G_\delta$. -/
theorem isGδ_cyclicVectors [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
    [SecondCountableTopology X] (T : X →L[𝕜] X) : IsGδ {x : X | IsCyclicVector T x} := by
  have heq : {x : X | IsCyclicVector T x} =
      {x : X | IsUniversalPoint (fun P : Polynomial 𝕜 ↦ ⇑(Polynomial.aeval T P)) x} := by
    ext x; exact isCyclicVector_iff_dense_aeval
  rw [heq]; exact isGδ_universalPoints fun P ↦ (Polynomial.aeval T P).continuous

end TopologicalCyclicity

section AdjointDenseRange

/-- On a seminormed space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a continuous linear
operator $S : X \to_L[\mathbb{K}] X$ has dense range if and only if its Banach transpose
`ContinuousLinearMap.precomp 𝕜 S` on `StrongDual 𝕜 X` has trivial kernel. -/
theorem denseRange_iff_ker_precomp_eq_bot {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (S : X →L[𝕜] X) :
    DenseRange S ↔
      (ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).ker = ⊥ := by
  constructor
  · intro hS; rw [LinearMap.ker_eq_bot']; intro f hf; ext y
    have hfy : f y ∈ closure (f '' Set.range S) :=
      image_closure_subset_closure_image f.continuous ⟨y, hS y, rfl⟩
    have hsub : f '' Set.range S ⊆ {(0 : 𝕜)} := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact DFunLike.congr_fun hf x
    simpa [closure_singleton] using closure_mono hsub hfy
  · intro hker y; by_contra hy
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    have : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
    have hconv : Convex ℝ (Set.range S) := by
      rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ a b _ _ _; exact ⟨(a : 𝕜) • x₁ + (b : 𝕜) • x₂, by simp⟩
    obtain ⟨f, u, hfu, huy⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv.closure isClosed_closure hy
    have hfx_zero : ∀ x : X, f (S x) = 0 := fun x ↦ by
      by_contra hfx
      let c : 𝕜 := (u : 𝕜) / f (S x)
      have hlt := hfu (S (c • x)) (subset_closure ⟨c • x, rfl⟩)
      dsimp only [c] at hlt
      rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx, RCLike.ofReal_re] at hlt
      exact lt_irrefl u hlt
    have hf_ker : f ∈
        (ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).ker := by
      rw [LinearMap.mem_ker]; ext x; exact hfx_zero x
    rw [hker, Submodule.mem_bot] at hf_ker; subst hf_ker
    have hu0 : RCLike.re ((0 : StrongDual 𝕜 X) 0) < u := hfu 0 (subset_closure ⟨0, map_zero S⟩)
    simp only [zero_apply, map_zero] at hu0 huy; linarith

/-- On a seminormed space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, $T - c \cdot I$ has
dense range if and only if $c$ is not an eigenvalue of the Banach transpose of $T$. -/
theorem denseRange_sub_smul_iff_not_hasEigenvalue_precomp {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {c : 𝕜} :
    DenseRange (T - c • ContinuousLinearMap.id 𝕜 X) ↔
      ¬ Module.End.HasEigenvalue
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap c := by
  rw [denseRange_iff_ker_precomp_eq_bot, Module.End.hasEigenvalue_iff, not_not,
    Module.End.eigenspace_def]
  suffices (ContinuousLinearMap.precomp 𝕜 (T - c • ContinuousLinearMap.id 𝕜 X) :
      StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).ker =
      LinearMap.ker ((ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).toLinearMap - c • 1) by rw [this]
  ext f; simp [ContinuousLinearMap.ext_iff, sub_eq_zero]

/-- On a complex seminormed space $X$, if the Banach transpose of $T : X \to_L[\mathbb{C}] X$ has no
eigenvalues, then $P(T)$ has dense range for every nonzero polynomial $P \in \mathbb{C}[X]$. -/
theorem denseRange_aeval_of_forall_not_hasEigenvalue_precomp {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c)
    {P : Polynomial ℂ} (hP : P ≠ 0) :
    DenseRange (Polynomial.aeval T P) := by
  have hprod : ∀ s : Multiset ℂ, DenseRange
      (Polynomial.aeval T (s.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod) := by
    intro s; induction s using Multiset.induction_on with
    | empty => simpa using Function.surjective_id.denseRange
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      have hfactor : Polynomial.aeval T (Polynomial.X - Polynomial.C a) =
          T - a • ContinuousLinearMap.id ℂ X := by simp [Algebra.algebraMap_eq_smul_one]; rfl
      change DenseRange (⇑(Polynomial.aeval T (Polynomial.X - Polynomial.C a)) ∘ _)
      exact (hfactor ▸ denseRange_sub_smul_iff_not_hasEigenvalue_precomp.mpr (hspec a)).comp ih
        (Polynomial.aeval T (Polynomial.X - Polynomial.C a)).continuous
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
  have ha₀ : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [hm, map_mul]
  have hC : DenseRange (Polynomial.aeval T (Polynomial.C P.leadingCoeff)) :=
    Function.Surjective.denseRange fun y ↦ ⟨P.leadingCoeff⁻¹ • y,
      by simp [Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ ha₀]⟩
  change DenseRange (⇑(Polynomial.aeval T (Polynomial.C P.leadingCoeff)) ∘ _)
  exact hC.comp (hprod m) (Polynomial.aeval T (Polynomial.C P.leadingCoeff)).continuous

end AdjointDenseRange

section BirkhoffCyclicity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma nonempty_sdiff_zero_of_isOpen [Nontrivial X] {W : Set X} (hW : IsOpen W)
    (hWne : W.Nonempty) : (W \ {0}).Nonempty := by
  have : PerfectSpace X := perfectSpace_of_module ℂ X
  obtain ⟨w, hwW⟩ := hWne
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨z, ⟨hzW, _⟩, hz0⟩ := preperfect_iff_nhds.mp hW.preperfect 0 hwW W (hW.mem_nhds hwW)
    exact ⟨z, hzW, hz0⟩
  · exact ⟨w, hwW, hw0⟩

private lemma exists_aeval_inter_nonempty_of_isCyclic {T : X →L[ℂ] X} (hT : IsCyclic T)
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c) :
    ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ P : Polynomial ℂ, ((Polynomial.aeval T P) '' U ∩ V).Nonempty := by
  obtain ⟨x, hx⟩ := isCyclic_iff.mp hT
  rw [isCyclicVector_iff_dense_aeval] at hx
  intro U V hU hUne hV hVne
  by_cases hnt : Nontrivial X
  · obtain ⟨_, ⟨huU, hu0⟩, P, rfl⟩ := hx.inter_open_nonempty (U \ {0})
      (hU.sdiff isClosed_singleton) (nonempty_sdiff_zero_of_isOpen hU hUne)
    have hP : P ≠ 0 := by rintro rfl; exact hu0 (by simp)
    have hdP := denseRange_aeval_of_forall_not_hasEigenvalue_precomp hspec hP
    obtain ⟨_, hvV, w, rfl⟩ := hdP.inter_open_nonempty V hV hVne
    obtain ⟨_, hwW, Q, rfl⟩ := hx.inter_open_nonempty (⇑(Polynomial.aeval T P) ⁻¹' V)
      (hV.preimage (Polynomial.aeval T P).continuous) ⟨w, hvV⟩
    refine ⟨Q, (Polynomial.aeval T Q) ((Polynomial.aeval T P) x),
      ⟨(Polynomial.aeval T P) x, huU, rfl⟩, ?_⟩
    have hcomm : (Polynomial.aeval T Q) ((Polynomial.aeval T P) x) =
        (Polynomial.aeval T P) ((Polynomial.aeval T Q) x) := by
      rw [← Function.comp_apply (f := ⇑(Polynomial.aeval T Q)), ← mul_apply_eq_comp, ← map_mul,
        mul_comm, map_mul, mul_apply_eq_comp, Function.comp_apply]
    rwa [hcomm]
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨u, huU⟩ := hUne; obtain ⟨v, hvV⟩ := hVne
    exact ⟨0, v, ⟨u, huU, Subsingleton.elim _ _⟩, hvV⟩

private lemma residual_cyclicVectors_of_forall_exists_aeval [SecondCountableTopology X]
    {T : X →L[ℂ] X}
    (htrans : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ P : Polynomial ℂ, ((Polynomial.aeval T P) '' U ∩ V).Nonempty) :
    {x : X | IsCyclicVector T x} ∈ residual X := by
  have heq : {x : X | IsCyclicVector T x} =
      {x : X | IsUniversalPoint (fun P : Polynomial ℂ ↦ ⇑(Polynomial.aeval T P)) x} := by
    ext x; exact isCyclicVector_iff_dense_aeval
  rw [heq]
  exact IsTopologicallyTransitiveFamily.residual_universalPoints
    (fun P ↦ (Polynomial.aeval T P).continuous) htrans

/-- On a second-countable complex normed space $X$, if $T : X \to_L[\mathbb{C}] X$ is topologically
cyclic and its Banach transpose has no eigenvalues, then `{x : X | IsCyclicVector T x}` is residual
in $X$. -/
theorem IsCyclic.residual_cyclicVectors [SecondCountableTopology X] {T : X →L[ℂ] X}
    (hT : IsCyclic T)
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c) :
    {x : X | IsCyclicVector T x} ∈ residual X :=
  residual_cyclicVectors_of_forall_exists_aeval (exists_aeval_inter_nonempty_of_isCyclic hT hspec)

/-- On a second-countable Baire complex normed space $X$, if $T : X \to_L[\mathbb{C}] X$ is
topologically cyclic and its Banach transpose has no eigenvalues, then the set of cyclic vectors of
$T$ is dense in $X$. -/
theorem IsCyclic.dense_cyclicVectors [SecondCountableTopology X] [BaireSpace X] {T : X →L[ℂ] X}
    (hT : IsCyclic T)
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c) :
    Dense {x : X | IsCyclicVector T x} :=
  dense_of_mem_residual (hT.residual_cyclicVectors hspec)

/-- Cyclic Birkhoff transitivity theorem on a second-countable Baire complex normed space $X$: if
the Banach transpose of $T : X \to_L[\mathbb{C}] X$ has no eigenvalues, then $T$ is topologically
cyclic if and only if for every pair of nonempty open subsets $U, V \subseteq X$, there exists a
polynomial $P \in \mathbb{C}[X]$ such that $P(T)(U) \cap V$ is nonempty. -/
theorem isCyclic_iff_exists_aeval_inter_nonempty [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[ℂ] X}
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c) :
    IsCyclic T ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ P : Polynomial ℂ, ((Polynomial.aeval T P) '' U ∩ V).Nonempty := by
  refine ⟨fun hT ↦ exists_aeval_inter_nonempty_of_isCyclic hT hspec, fun htrans ↦ ?_⟩
  obtain ⟨x, hx⟩ := (dense_of_mem_residual
    (residual_cyclicVectors_of_forall_exists_aeval htrans)).nonempty
  exact isCyclic_iff.mpr ⟨x, hx⟩

end BirkhoffCyclicity

/-! ### Section 2: Positive Supercyclicity Theorem -/

section PositiveSupercyclicity

private lemma tendsto_of_mem_ball_inv_succ {Y : Type*} [PseudoMetricSpace Y] {u : ℕ → Y} {y : Y}
    (hball : ∀ k : ℕ, u k ∈ Metric.ball y (1 / ((k : ℝ) + 1))) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Filter.Tendsto (fun j : ℕ ↦ u (φ j)) Filter.atTop (nhds y) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun j hj ↦ ?_⟩
  have hk : K ≤ φ j := le_trans hj (hφ.id_le j)
  have hlt : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact (Metric.mem_ball.mp (hball (φ j))).trans_le (hlt.trans hK.le)

private lemma tendsto_of_sphere_pow {g : ℕ → ℂ} {L : ℂ} {m : ℕ} {ω : ℕ → ℂ}
    (hnorm : ∀ k : ℕ, ‖ω k‖ = 1) (hg : ∀ k : ℕ, g k = ω k ^ m)
    (hlim : ∀ (ψ : ℕ → ℕ) (ω_star : ℂ), StrictMono ψ → ‖ω_star‖ = 1 →
      Filter.Tendsto (fun l : ℕ ↦ ω (ψ l)) Filter.atTop (nhds ω_star) → ω_star ^ m = L) :
    Filter.Tendsto g Filter.atTop (nhds L) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose idx hidx_ge hidx_dist using hfreq
  let φ : ℕ → ℕ := fun j ↦ Nat.rec (idx 0) (fun _ prev ↦ idx (prev + 1)) j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hidx_ge (φ j + 1))
  have hφ_far : ∀ j : ℕ, ε ≤ ‖g (φ j) - L‖ := fun j ↦ by
    cases j with
    | zero => simpa [Complex.dist_eq, φ] using hidx_dist 0
    | succ j => simpa [Complex.dist_eq, φ] using hidx_dist (φ j + 1)
  have hsp : ∀ j : ℕ, ω (φ j) ∈ Metric.sphere (0 : ℂ) 1 := fun j ↦ by simp [hnorm (φ j)]
  obtain ⟨ω_star, hω_sp, ψ, hψ_mono, hψ_lim⟩ := (isCompact_sphere (0 : ℂ) 1).isSeqCompact hsp
  have hpow : ω_star ^ m = L :=
    hlim (φ ∘ ψ) ω_star (hφ_mono.comp hψ_mono) (by simpa using hω_sp) hψ_lim
  have hpow_lim : Filter.Tendsto (fun l : ℕ ↦ g (φ (ψ l))) Filter.atTop (nhds L) :=
    (hpow ▸ hψ_lim.pow m).congr fun l ↦ (hg (φ (ψ l))).symm
  obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp hpow_lim ε hε
  have hlt := hl l le_rfl; rw [Complex.dist_eq] at hlt; linarith [hφ_far (ψ l)]

private lemma abs_arg_lt_pi_div_two_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : ‖z - 1‖ < 1) :
    |Complex.arg z| < Real.pi / 2 := by
  have hre : z.re = Real.cos (Complex.arg z) := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rw [hz, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re] at h; exact h.symm
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    have hle := Complex.re_le_norm (1 - z)
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev, hre] at hle; linarith
  by_contra hge; push Not at hge
  have hcos_nonpos : Real.cos |Complex.arg z| ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (le_trans (abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩)
        (by linarith [Real.pi_pos]))
  rw [Real.cos_abs] at hcos_nonpos; linarith

private lemma arg_mul_of_norm_eq_one {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (hd₁ : ‖z₁ - 1‖ < 1) (hd₂ : ‖z₂ - 1‖ < 1) :
    Complex.arg (z₁ * z₂) = Complex.arg z₁ + Complex.arg z₂ := by
  have hz₁ : z₁ ≠ 0 := norm_ne_zero_iff.mp (h₁ ▸ one_ne_zero)
  have hz₂ : z₂ ≠ 0 := norm_ne_zero_iff.mp (h₂ ▸ one_ne_zero)
  have ha₁ := abs_lt.mp (abs_arg_lt_pi_div_two_of_norm_eq_one h₁ hd₁)
  have ha₂ := abs_lt.mp (abs_arg_lt_pi_div_two_of_norm_eq_one h₂ hd₂)
  exact (Complex.arg_mul_eq_add_arg_iff hz₁ hz₂).mpr ⟨by linarith, by linarith⟩

private lemma arg_div_of_norm_eq_one {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (hd₁ : ‖z₁ - 1‖ < 1) (hd₂ : ‖z₂ - 1‖ < 1) :
    Complex.arg (z₁ / z₂) = Complex.arg z₁ - Complex.arg z₂ := by
  have hz₂ : z₂ ≠ 0 := norm_ne_zero_iff.mp (h₂ ▸ one_ne_zero)
  have hinv_norm : ‖z₂⁻¹‖ = 1 := by simp [h₂]
  have hinv_dist : ‖z₂⁻¹ - 1‖ < 1 := by
    have hinv_mul : z₂⁻¹ - 1 = z₂⁻¹ * (1 - z₂) := by field_simp [hz₂]
    rw [hinv_mul, norm_mul, hinv_norm, one_mul, norm_sub_rev]; exact hd₂
  have hsum0 : Complex.arg z₂ + Complex.arg z₂⁻¹ = 0 := by
    rw [← arg_mul_of_norm_eq_one h₂ hinv_norm hd₂ hinv_dist, mul_inv_cancel₀ hz₂, Complex.arg_one]
  rw [div_eq_mul_inv, arg_mul_of_norm_eq_one h₁ hinv_norm hd₁ hinv_dist]; linarith

private lemma closed_addSubgroup_dichotomy (H : AddSubgroup ℝ) (hH_cl : IsClosed (H : Set ℝ))
    (h2pi : 2 * Real.pi ∈ H) :
    (H : Set ℝ) = Set.univ ∨
      ∃ m : ℕ, 1 ≤ m ∧ ∀ θ ∈ H, ∃ k : ℤ, (m : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
  let A : Set ℝ := (H : Set ℝ) ∩ Set.Ioi 0
  have hA_ne : A.Nonempty := ⟨2 * Real.pi, h2pi, Real.two_pi_pos⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ h ↦ h.2.le⟩
  let t₀ : ℝ := sInf A
  rcases eq_or_lt_of_le (le_csInf hA_ne fun _ h ↦ h.2.le) with ht₀_zero | ht₀_pos
  · left; refine Set.eq_univ_of_forall fun θ ↦
      hH_cl.closure_eq ▸ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, ⟨hδH, hδ_pos⟩, hδ_lt⟩ := exists_lt_of_csInf_lt hA_ne (ht₀_zero.symm ▸ hε)
    let k : ℤ := ⌊θ / δ⌋
    refine ⟨k • δ, H.zsmul_mem hδH k, ?_⟩; rw [Real.dist_eq, zsmul_eq_mul]
    have hle : (k : ℝ) * δ ≤ θ := (le_div_iff₀ hδ_pos).mp (Int.floor_le (θ / δ))
    have hlt : θ < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (θ / δ))
    rw [abs_of_nonneg (by linarith)]; linarith
  · right
    have ht₀_mem : t₀ ∈ H := show t₀ ∈ (H : Set ℝ) from
      hH_cl.closure_eq ▸ closure_mono Set.inter_subset_left (csInf_mem_closure hA_ne hA_bdd)
    have hmult : ∀ θ ∈ H, ∃ k : ℤ, θ = (k : ℝ) * t₀ := fun θ hθ ↦ by
      let k : ℤ := ⌊θ / t₀⌋; let r : ℝ := θ - (k : ℝ) * t₀
      have hrH : r ∈ H := by simpa [r, zsmul_eq_mul] using H.sub_mem hθ (H.zsmul_mem ht₀_mem k)
      have hr0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ ht₀_pos).mp (Int.floor_le (θ / t₀)))
      have hrt₀ : r < t₀ := by
        have hlt : θ < ((k : ℝ) + 1) * t₀ :=
          (div_lt_iff₀ ht₀_pos).mp (Int.lt_floor_add_one (θ / t₀))
        linarith
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
      · exact ⟨k, by linarith⟩
      · exact False.elim ((not_lt_of_ge (csInf_le hA_bdd ⟨hrH, hr_pos⟩)) hrt₀)
    obtain ⟨k₀, hk₀⟩ := hmult (2 * Real.pi) h2pi
    have hk₀_pos : 0 < k₀ :=
      Int.cast_pos.mp (pos_of_mul_pos_left (hk₀ ▸ Real.two_pi_pos) ht₀_pos.le)
    let m : ℕ := k₀.toNat
    have hm_cast : (m : ℝ) = (k₀ : ℝ) := by
      have : (m : ℤ) = k₀ := Int.toNat_of_nonneg hk₀_pos.le
      exact_mod_cast this
    refine ⟨m, by omega, fun θ hθ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hmult θ hθ
    exact ⟨k, calc
      (m : ℝ) * ((k : ℝ) * t₀) = (k : ℝ) * ((k₀ : ℝ) * t₀) := by rw [hm_cast]; ring
      _ = (k : ℝ) * (2 * Real.pi) := by rw [hk₀]⟩

private lemma grid_winding_sum_eq_zero {N : ℕ} {z : ℕ → ℕ → ℂ}
    (hz_norm : ∀ j k : ℕ, ‖z j k‖ = 1) (hz_per : ∀ j : ℕ, z j N = z j 0)
    (hz0 : ∀ r : ℕ, z 0 r = z 0 0)
    (hrc : ∀ {j₁ k₁ j₂ k₂ : ℕ}, j₁ ≤ N → k₁ ≤ N → j₂ ≤ N → k₂ ≤ N →
      |(j₁ : ℝ) - (j₂ : ℝ)| ≤ 1 → |(k₁ : ℝ) - (k₂ : ℝ)| ≤ 1 →
      ‖z j₁ k₁ / z j₂ k₂ - 1‖ < 1) :
    ∑ k ∈ Finset.range N, Complex.arg (z N (k + 1) / z N k) = 0 := by
  let W : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range N, Complex.arg (z j (k + 1) / z j k)
  have hW0 : W 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [hz0 (k + 1), hz0 k, div_self (norm_ne_zero_iff.mp (hz_norm 0 0 ▸ one_ne_zero)),
      Complex.arg_one]
  have hW_step : ∀ j < N, W (j + 1) = W j := fun j hj ↦ by
    have hplaq : ∀ k ∈ Finset.range N,
        Complex.arg (z (j + 1) (k + 1) / z (j + 1) k) - Complex.arg (z j (k + 1) / z j k) =
          Complex.arg (z (j + 1) (k + 1) / z j (k + 1)) - Complex.arg (z (j + 1) k / z j k) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have ha : z j k ≠ 0 := norm_ne_zero_iff.mp (hz_norm j k ▸ one_ne_zero)
      have hb : z j (k + 1) ≠ 0 := norm_ne_zero_iff.mp (hz_norm j (k + 1) ▸ one_ne_zero)
      have hc : z (j + 1) k ≠ 0 := norm_ne_zero_iff.mp (hz_norm (j + 1) k ▸ one_ne_zero)
      have hmul_eq : (z (j + 1) (k + 1) / z j (k + 1)) * (z j (k + 1) / z j k) =
          (z (j + 1) (k + 1) / z (j + 1) k) * (z (j + 1) k / z j k) := by field_simp [ha, hb, hc]
      have hcongr := congrArg Complex.arg hmul_eq
      rw [arg_mul_of_norm_eq_one (by simp [hz_norm]) (by simp [hz_norm])
          (hrc hj hk_lt hj.le hk_lt (by push_cast; norm_num) (by norm_num))
          (hrc hj.le hk_lt hj.le hk_lt.le (by norm_num) (by push_cast; norm_num)),
        arg_mul_of_norm_eq_one (by simp [hz_norm]) (by simp [hz_norm])
          (hrc hj hk_lt hj hk_lt.le (by norm_num) (by push_cast; norm_num))
          (hrc hj hk_lt.le hj.le hk_lt.le (by push_cast; norm_num) (by norm_num))] at hcongr
      linarith
    have hsub_sum : W (j + 1) - W j = ∑ k ∈ Finset.range N,
        (Complex.arg (z (j + 1) (k + 1) / z j (k + 1)) - Complex.arg (z (j + 1) k / z j k)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hplaq
    rw [Finset.sum_range_sub (fun k ↦ Complex.arg (z (j + 1) k / z j k)) N,
      hz_per (j + 1), hz_per j, sub_self] at hsub_sum
    linarith
  have hind : ∀ j ≤ N, W j = 0 := by
    intro j; induction j with
    | zero => intro _; exact hW0
    | succ j ih => intro hj; rw [hW_step j (Nat.lt_of_succ_le hj), ih (Nat.le_of_succ_le hj)]
  exact hind N le_rfl

private lemma false_of_unit_circle_homotopy {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    {f : ℂ → ℂ} (hf_cont : Continuous f) (hf_norm : ∀ z : ℂ, ‖f z‖ = 1)
    {u : ℝ → ℂ} (hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1) (hu_close : ∀ θ : ℝ, ‖u θ - 1‖ < 1 / 4)
    (hu_per : ∀ θ : ℝ, u (θ + 2 * Real.pi) = u θ)
    (hf_polar : ∀ θ : ℝ, f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(m : ℂ) * ((θ + Real.pi : ℝ) : ℂ) * Complex.I) * u θ) :
    False := by
  let H : ℝ × ℝ → ℂ := fun p ↦ f (((p.1 * R : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hH_cont : Continuous H := hf_cont.comp
    ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hH_per : ∀ s θ : ℝ, H (s, θ + 2 * Real.pi) = H (s, θ) := fun s θ ↦ by
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [H, hexp]
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont.continuousOn)
    (1 / 4) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (12 * (m : ℝ)) (max (1 / δ) (2 * Real.pi / δ)))
  let N : ℕ := N₀ + 1
  have hN_gt : max (12 * (m : ℝ)) (max (1 / δ) (2 * Real.pi / δ)) < (N : ℝ) :=
    hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hmN : 12 * (m : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
  have h1N : 1 / (N : ℝ) < δ := by
    have h : 1 / δ < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
    exact (div_lt_iff₀ hN_pos).mpr (((div_lt_iff₀ hδ_pos).mp h).trans_eq (mul_comm _ _))
  have h2piN : 2 * Real.pi / (N : ℝ) < δ := by
    have h : 2 * Real.pi / δ < (N : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt
    exact (div_lt_iff₀ hN_pos).mpr (((div_lt_iff₀ hδ_pos).mp h).trans_eq (mul_comm _ _))
  let z : ℕ → ℕ → ℂ := fun j k ↦ H ((j : ℝ) / (N : ℝ), 2 * Real.pi * (k : ℝ) / (N : ℝ))
  have hz_norm : ∀ j k : ℕ, ‖z j k‖ = 1 := fun _ _ ↦ hf_norm _
  have hz_per : ∀ j : ℕ, z j N = z j 0 := fun j ↦ by
    have hN' : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 0 + 2 * Real.pi := by
      rw [mul_div_cancel_right₀ _ hN_pos.ne', zero_add]
    have h0' : 2 * Real.pi * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    dsimp only [z]; rw [hN', h0']; exact hH_per _ 0
  have hz_mem : ∀ {j k : ℕ}, j ≤ N → k ≤ N →
      ((j : ℝ) / (N : ℝ), 2 * Real.pi * (k : ℝ) / (N : ℝ)) ∈ K := fun hj hk ↦
    ⟨⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)⟩, ⟨by positivity,
      (div_le_iff₀ hN_pos).mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) Real.two_pi_pos.le)⟩⟩
  have hWN_zero : ∑ k ∈ Finset.range N, Complex.arg (z N (k + 1) / z N k) = 0 :=
    grid_winding_sum_eq_zero hz_norm hz_per (fun _ ↦ by simp [z, H])
      fun {j₁ k₁ j₂ k₂} hj₁ hk₁ hj₂ hk₂ hdj hdk ↦ by
        have hdist : dist ((j₁ : ℝ) / (N : ℝ), 2 * Real.pi * (k₁ : ℝ) / (N : ℝ))
            ((j₂ : ℝ) / (N : ℝ), 2 * Real.pi * (k₂ : ℝ) / (N : ℝ)) < δ := by
          rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN_pos]
            exact (div_le_div_of_nonneg_right hdj hN_pos.le).trans_lt h1N
          · rw [Real.dist_eq, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos Real.two_pi_pos,
              abs_of_pos hN_pos]
            exact (div_le_div_of_nonneg_right (by nlinarith [Real.two_pi_pos])
              hN_pos.le).trans_lt h2piN
        have hH_lt : ‖z j₁ k₁ - z j₂ k₂‖ < 1 / 4 := by
          simpa [Complex.dist_eq] using hδ _ (hz_mem hj₁ hk₁) _ (hz_mem hj₂ hk₂) hdist
        have hz₂_ne : z j₂ k₂ ≠ 0 := norm_ne_zero_iff.mp (hz_norm j₂ k₂ ▸ one_ne_zero)
        have hsub : z j₁ k₁ / z j₂ k₂ - 1 = (z j₁ k₁ - z j₂ k₂) / z j₂ k₂ := by field_simp [hz₂_ne]
        rw [hsub, norm_div, hz_norm, div_one]; linarith
  let α : ℝ := -2 * Real.pi * (m : ℝ) / (N : ℝ)
  let ζ : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hα_neg : α < 0 := div_neg_of_neg_of_pos
    (by have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; nlinarith [Real.pi_pos]) hN_pos
  have hα_gt : -Real.pi / 6 < α := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6) hN_pos]; nlinarith [Real.pi_pos, hmN]
  have harg_ζ : Complex.arg ζ = α := by
    have hcs : ζ = (1 : ℝ) * (Complex.cos α + Complex.sin α * Complex.I) := by
      simp [ζ, Complex.exp_mul_I]
    rw [hcs, Complex.arg_mul_cos_add_sin_mul_I zero_lt_one
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  let θ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have hWN_val : ∑ k ∈ Finset.range N, Complex.arg (z N (k + 1) / z N k) =
      -2 * Real.pi * (m : ℝ) := by
    have hterm : ∀ k ∈ Finset.range N, Complex.arg (z N (k + 1) / z N k) =
        α + (Complex.arg (u (θ (k + 1))) - Complex.arg (u (θ k))) := fun k _ ↦ by
      have hzN : ∀ r : ℕ, z N r =
          Complex.exp (-(m : ℂ) * ((θ r + Real.pi : ℝ) : ℂ) * Complex.I) * u (θ r) := fun r ↦ by
        simp only [z, H, div_self hN_pos.ne', one_mul]; exact hf_polar (θ r)
      have hexp_ne : Complex.exp (-(m : ℂ) * ((θ k + Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        Complex.exp_ne_zero _
      have hu_ne : u (θ k) ≠ 0 := norm_ne_zero_iff.mp (hu_norm (θ k) ▸ one_ne_zero)
      have hratio_eq : z N (k + 1) / z N k = ζ * (u (θ (k + 1)) / u (θ k)) := by
        rw [hzN (k + 1), hzN k]
        have hexp_div : Complex.exp (-(m : ℂ) * ((θ (k + 1) + Real.pi : ℝ) : ℂ) * Complex.I) /
            Complex.exp (-(m : ℂ) * ((θ k + Real.pi : ℝ) : ℂ) * Complex.I) = ζ := by
          rw [← Complex.exp_sub]; congr 1
          simp only [α, θ, Nat.cast_add, Nat.cast_one, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_natCast]
          have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N₀)
          field_simp [hNc]; ring
        rw [← hexp_div]; field_simp [hexp_ne, hu_ne]
      have hur_norm : ‖u (θ (k + 1)) / u (θ k)‖ = 1 := by simp [hu_norm]
      have hur_dist : ‖u (θ (k + 1)) / u (θ k) - 1‖ < 1 := by
        have hsub : u (θ (k + 1)) / u (θ k) - 1 =
            ((u (θ (k + 1)) - 1) - (u (θ k) - 1)) / u (θ k) := by field_simp [hu_ne]; ring
        rw [hsub, norm_div, hu_norm, div_one]
        linarith [norm_sub_le (u (θ (k + 1)) - 1) (u (θ k) - 1), hu_close (θ (k + 1)),
          hu_close (θ k)]
      have hur_arg := abs_lt.mp (abs_arg_lt_pi_div_two_of_norm_eq_one hur_norm hur_dist)
      have hur_ne : u (θ (k + 1)) / u (θ k) ≠ 0 := norm_ne_zero_iff.mp (hur_norm ▸ one_ne_zero)
      rw [hratio_eq, (Complex.arg_mul_eq_add_arg_iff (Complex.exp_ne_zero _) hur_ne).mpr
        ⟨by linarith [harg_ζ, Real.pi_pos], by linarith [harg_ζ, Real.pi_pos]⟩, harg_ζ,
        arg_div_of_norm_eq_one (hu_norm _) (hu_norm _)
          ((hu_close _).trans (by norm_num)) ((hu_close _).trans (by norm_num))]
    have hθN : u (θ N) = u (θ 0) := by
      have hN' : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 0 + 2 * Real.pi := by
        rw [mul_div_cancel_right₀ _ hN_pos.ne', zero_add]
      dsimp only [θ]; rw [hN', show 2 * Real.pi * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 by simp]
      exact hu_per 0
    calc ∑ k ∈ Finset.range N, Complex.arg (z N (k + 1) / z N k) = ∑ k ∈ Finset.range N,
          (α + (Complex.arg (u (θ (k + 1))) - Complex.arg (u (θ k)))) := Finset.sum_congr rfl hterm
      _ = (N : ℝ) * α + (Complex.arg (u (θ N)) - Complex.arg (u (θ 0))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_range_sub (fun k ↦ Complex.arg (u (θ k))) N]
      _ = -2 * Real.pi * (m : ℝ) := by
          rw [hθN, sub_self, add_zero]; simp [α, mul_div_cancel₀ _ hN_pos.ne']
  nlinarith [show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr hm, hWN_zero, hWN_val, Real.pi_pos]

private def posOrbitClosure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (x : X) : Set X :=
  closure {y : X | ∃ (a : ℝ) (n : ℕ), 0 < a ∧ (a : ℂ) • (T ^ n) x = y}

private def posUnitStabilizer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (x : X) : Set ℂ :=
  {ω : ℂ | ‖ω‖ = 1 ∧ ω • x ∈ posOrbitClosure T x}

private lemma posOrbitClosure_invariance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {x : X} (hx : IsSupercyclicVector T x) :
    (0 : X) ∈ posOrbitClosure T x ∧
      (∀ {a : ℝ}, 0 < a → ∀ {v : X}, v ∈ posOrbitClosure T x → (a : ℂ) • v ∈ posOrbitClosure T x) ∧
      (∀ y : X, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • y ∈ posOrbitClosure T x) ∧
      (∀ (Q : Polynomial ℂ) {ω : ℂ}, ω • (Polynomial.aeval T Q) x ∈ posOrbitClosure T x →
        ∀ v ∈ posOrbitClosure T x, ω • (Polynomial.aeval T Q) v ∈ posOrbitClosure T x) := by
  have h0_F₀ : (0 : X) ∈ posOrbitClosure T x := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let a : ℝ := ε / (2 * (‖x‖ + 1)); have ha : 0 < a := by positivity
    refine ⟨(a : ℂ) • x, ⟨a, 0, ha, by simp⟩, ?_⟩
    rw [dist_zero_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have heq : a * (2 * (‖x‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [norm_nonneg x, heq]
  have hpos_smul : ∀ {a : ℝ}, 0 < a → ∀ {v : X}, v ∈ posOrbitClosure T x →
      (a : ℂ) • v ∈ posOrbitClosure T x := fun {a} ha {v} hv ↦ by
    refine closure_mono ?_ (image_closure_subset_closure_image
      (continuous_const_smul (a : ℂ)) ⟨v, hv, rfl⟩)
    rintro _ ⟨_, ⟨b, n, hb, rfl⟩, rfl⟩
    exact ⟨a * b, n, mul_pos ha hb, by rw [Complex.ofReal_mul, mul_smul]⟩
  have hpow_F₀ : ∀ (n : ℕ) {v : X}, v ∈ posOrbitClosure T x →
      (T ^ n) v ∈ posOrbitClosure T x := fun n {v} hv ↦ by
    refine closure_mono ?_ (image_closure_subset_closure_image (T ^ n).continuous ⟨v, hv, rfl⟩)
    rintro _ ⟨_, ⟨b, k, hb, rfl⟩, rfl⟩
    exact ⟨b, n + k, hb, by rw [map_smul, pow_add, mul_apply_eq_comp]⟩
  have hex_unit : ∀ y : X, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • y ∈ posOrbitClosure T x := fun y ↦ by
    by_cases hy0 : y = 0
    · exact ⟨1, norm_one, by simpa [hy0] using h0_F₀⟩
    · have hx' := isSupercyclicVector_iff_ne_zero.mp hx
      have hball : ∀ k : ℕ, ∃ (c : ℂ) (n : ℕ), c ≠ 0 ∧
          c • (T ^ n) x ∈ Metric.ball y (1 / ((k : ℝ) + 1)) := fun k ↦ by
        obtain ⟨_, hz, c, n, hc, rfl⟩ := hx'.inter_open_nonempty
          (Metric.ball y (1 / ((k : ℝ) + 1))) Metric.isOpen_ball
          (Metric.nonempty_ball.mpr (by positivity))
        exact ⟨c, n, hc, hz⟩
      choose c_s n_s hc_s hball_s using hball
      let u_s : ℕ → ℂ := fun k ↦ (‖c_s k‖ : ℂ) * (c_s k)⁻¹
      have hu_m : ∀ k : ℕ, u_s k ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦ by
        simp [u_s, norm_ne_zero_iff.mpr (hc_s k)]
      obtain ⟨ω, hω_sp, φ, hφ_m, hφ_l⟩ := (isCompact_sphere (0 : ℂ) 1).isSeqCompact hu_m
      refine ⟨ω, by simpa using hω_sp,
        isClosed_closure.mem_of_tendsto (hφ_l.smul (tendsto_of_mem_ball_inv_succ hball_s hφ_m))
          (Filter.Eventually.of_forall fun j ↦ ?_)⟩
      refine subset_closure ⟨‖c_s (φ j)‖, n_s (φ j), norm_pos_iff.mpr (hc_s (φ j)), ?_⟩
      dsimp only [Function.comp_apply, u_s]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc_s (φ j)), mul_one]
  refine ⟨h0_F₀, hpos_smul, hex_unit, fun Q {ω} hωx v hv ↦ ?_⟩
  refine closure_minimal ?_
    (isClosed_closure.preimage ((Polynomial.aeval T Q).continuous.const_smul ω)) hv
  rintro _ ⟨a, n, ha, rfl⟩
  have hcomm : (Polynomial.aeval T Q) ((T ^ n) x) = (T ^ n) ((Polynomial.aeval T Q) x) := by
    rw [show T ^ n = Polynomial.aeval T ((Polynomial.X : Polynomial ℂ) ^ n) by simp,
      ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
  change ω • (Polynomial.aeval T Q) ((a : ℂ) • (T ^ n) x) ∈ posOrbitClosure T x
  rw [map_smul, hcomm, smul_comm ω (a : ℂ), ← map_smul (T ^ n)]
  exact hpos_smul ha (hpow_F₀ n hωx)

private lemma posOrbitClosure_eq_univ_or_torsion {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {x : X} (hx : IsSupercyclicVector T x) :
    posOrbitClosure T x = Set.univ ∨
      ∃ m : ℕ, 1 ≤ m ∧
        (∀ {ω₁ ω₂ : ℂ}, ω₁ ∈ posUnitStabilizer T x → ω₂ ∈ posUnitStabilizer T x →
          ω₂⁻¹ * ω₁ ∈ posUnitStabilizer T x) ∧
        (∀ {ω : ℂ}, ω ∈ posUnitStabilizer T x → ω ^ m = 1) := by
  obtain ⟨_, _, hex_unit, haeval_F₀⟩ := posOrbitClosure_invariance hx
  have hx_F₀ : x ∈ posOrbitClosure T x := subset_closure ⟨1, 0, zero_lt_one, by simp⟩
  have hS_act : ∀ {ω : ℂ}, ω ∈ posUnitStabilizer T x → ∀ v ∈ posOrbitClosure T x,
      ω • v ∈ posOrbitClosure T x := fun hω v hv ↦ by
    simpa using haeval_F₀ 1 (by simpa using hω.2) v hv
  have h1_S : (1 : ℂ) ∈ posUnitStabilizer T x := ⟨norm_one, by simpa using hx_F₀⟩
  have hS_cl : IsClosed (posUnitStabilizer T x) :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_closure.preimage (continuous_id.smul continuous_const))
  have hS_mul : ∀ {ω₁ ω₂ : ℂ}, ω₁ ∈ posUnitStabilizer T x → ω₂ ∈ posUnitStabilizer T x →
      ω₁ * ω₂ ∈ posUnitStabilizer T x := fun h₁ h₂ ↦
    ⟨by rw [norm_mul, h₁.1, h₂.1, mul_one], by rw [mul_smul]; exact hS_act h₁ _ h₂.2⟩
  have hS_pow : ∀ {ω : ℂ}, ω ∈ posUnitStabilizer T x → ∀ n : ℕ, ω ^ n ∈ posUnitStabilizer T x := by
    intro ω hω n; induction n with
    | zero => simpa using h1_S
    | succ n ih => rw [pow_succ]; exact hS_mul ih hω
  have hS_inv : ∀ {ω : ℂ}, ω ∈ posUnitStabilizer T x → ω⁻¹ ∈ posUnitStabilizer T x :=
      fun {ω} hω ↦ by
    have hsp : ∀ k : ℕ, ω ^ k ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦ by simp [hω.1]
    obtain ⟨z, hz_sp, φ, hφ_m, hφ_l⟩ := (isCompact_sphere (0 : ℂ) 1).isSeqCompact hsp
    have hz_norm : ‖z‖ = 1 := by simpa using hz_sp
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ one_ne_zero)
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (hω.1 ▸ one_ne_zero)
    let d : ℕ → ℕ := fun j ↦ φ (j + 1) - (φ j + 1)
    have hd_eq : ∀ j : ℕ, ω ^ d j = ω ^ φ (j + 1) * (ω ^ φ j)⁻¹ * ω⁻¹ := fun j ↦ by
      have hlt : φ j < φ (j + 1) := hφ_m (show j < j + 1 by omega)
      have hexp : φ (j + 1) = d j + φ j + 1 := by simp [d]; omega
      rw [hexp, pow_succ, pow_add]; field_simp [hω_ne]
    have hprod := ((hφ_l.comp (Filter.tendsto_add_atTop_nat 1)).mul (hφ_l.inv₀ hz_ne)).mul
      (tendsto_const_nhds (x := ω⁻¹))
    rw [mul_inv_cancel₀ hz_ne, one_mul] at hprod
    exact hS_cl.mem_of_tendsto (hprod.congr fun j ↦ (hd_eq j).symm)
      (Filter.Eventually.of_forall fun j ↦ hS_pow hω (d j))
  let H_grp : AddSubgroup ℝ :=
    { carrier := {θ : ℝ | Complex.exp ((θ : ℂ) * Complex.I) ∈ posUnitStabilizer T x}
      zero_mem' := by simpa using h1_S
      add_mem' := fun {a b} ha hb ↦ by
        change Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) ∈ posUnitStabilizer T x
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]; exact hS_mul ha hb
      neg_mem' := fun {a} ha ↦ by
        change Complex.exp (((-a : ℝ) : ℂ) * Complex.I) ∈ posUnitStabilizer T x
        rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]; exact hS_inv ha }
  have hH_cl : IsClosed (H_grp : Set ℝ) := hS_cl.preimage (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))
  have h2pi_H : 2 * Real.pi ∈ H_grp := by
    change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ∈ posUnitStabilizer T x
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]; exact h1_S
  rcases closed_addSubgroup_dichotomy H_grp hH_cl h2pi_H with hH_univ | ⟨m, hm1, hm_tors⟩
  · left; refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨ω, hω1, hωy⟩ := hex_unit y
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (hω1 ▸ one_ne_zero)
    have hexp_eq : Complex.exp ((Complex.arg ω : ℂ) * Complex.I) = ω := by
      simpa [hω1] using Complex.norm_mul_exp_arg_mul_I ω
    have hω_S : ω ∈ posUnitStabilizer T x := hexp_eq ▸
      (hH_univ ▸ Set.mem_univ (Complex.arg ω) : Complex.arg ω ∈ (H_grp : Set ℝ))
    simpa [inv_smul_smul₀ hω_ne] using hS_act (hS_inv hω_S) _ hωy
  · right; refine ⟨m, hm1, fun h₁ h₂ ↦ hS_mul (hS_inv h₂) h₁, fun {ω} hω ↦ ?_⟩
    have hexp_eq : Complex.exp ((Complex.arg ω : ℂ) * Complex.I) = ω := by
      simpa [hω.1] using Complex.norm_mul_exp_arg_mul_I ω
    obtain ⟨k, hk⟩ := hm_tors (Complex.arg ω) (by
      change Complex.exp ((Complex.arg ω : ℂ) * Complex.I) ∈ posUnitStabilizer T x; rwa [hexp_eq])
    have hk' := congrArg Complex.ofReal hk; push_cast at hk'
    rw [← hexp_eq, ← Complex.exp_nat_mul,
      show (m : ℂ) * ((Complex.arg ω : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        rw [← mul_assoc, hk']; ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exists_polyPhasePower {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X}
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c)
    {x : X} (hx : IsSupercyclicVector T x) {m : ℕ}
    (hS_div : ∀ {ω₁ ω₂ : ℂ}, ω₁ ∈ posUnitStabilizer T x → ω₂ ∈ posUnitStabilizer T x →
      ω₂⁻¹ * ω₁ ∈ posUnitStabilizer T x)
    (hS_tors : ∀ {ω : ℂ}, ω ∈ posUnitStabilizer T x → ω ^ m = 1) :
    ∃ G : {Q : Polynomial ℂ // Q ≠ 0} → ℂ,
      (∀ Q, ‖G Q‖ = 1) ∧
      (∀ {r : ℝ} (hr : 0 < r) (θ : ℝ) (Q : {Q : Polynomial ℂ // Q ≠ 0}),
        G ⟨(Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)) • Q.1,
          smul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
            (Complex.ofReal_ne_zero.mpr hr.ne')) Q.2⟩ =
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) * G Q) ∧
      (∀ Q_s : ℕ → {Q : Polynomial ℂ // Q ≠ 0},
        Filter.Tendsto (fun k ↦ (Polynomial.aeval T (Q_s k).1) x) Filter.atTop (nhds x) →
        Filter.Tendsto (fun k ↦ G (Q_s k)) Filter.atTop (nhds 1)) ∧
      Continuous fun z : ℂ ↦ G ⟨Polynomial.X - Polynomial.C z, Polynomial.X_sub_C_ne_zero z⟩ := by
  obtain ⟨_, hpos_smul, hex_unit, haeval_F₀⟩ := posOrbitClosure_invariance hx
  have huniq : ∀ {Q : Polynomial ℂ} (hQ : Q ≠ 0) {ω₁ ω₂ : ℂ},
      ‖ω₁‖ = 1 → ω₁ • (Polynomial.aeval T Q) x ∈ posOrbitClosure T x →
      ‖ω₂‖ = 1 → ω₂ • (Polynomial.aeval T Q) x ∈ posOrbitClosure T x → ω₁ ^ m = ω₂ ^ m := by
    intro Q hQ ω₁ ω₂ h₁_n h₁_m h₂_n h₂_m
    have hdRQ := (denseRange_aeval_of_forall_not_hasEigenvalue_precomp hspec hQ).dense_image
      (Polynomial.aeval T Q).continuous (isCyclicVector_iff_dense_aeval.mp hx.isCyclicVector)
    have hex_R : ∀ k : ℕ, ∃ R : Polynomial ℂ,
        (Polynomial.aeval T (R * Q)) x ∈ Metric.ball x (1 / ((k : ℝ) + 1)) := fun k ↦ by
      obtain ⟨_, hz, _, ⟨R, rfl⟩, rfl⟩ := hdRQ.inter_open_nonempty
        (Metric.ball x (1 / ((k : ℝ) + 1))) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by positivity))
      exact ⟨R, by rw [mul_comm, map_mul, mul_apply_eq_comp]; exact hz⟩
    choose R_s hR_s using hex_R
    choose u_s hu_n hu_m using fun k ↦ hex_unit ((Polynomial.aeval T (R_s k)) x)
    have hu_sp : ∀ k : ℕ, u_s k ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦ by simp [hu_n k]
    obtain ⟨u_st, hu_st_sp, φ, hφ_m, hφ_l⟩ := (isCompact_sphere (0 : ℂ) 1).isSeqCompact hu_sp
    have hu_st_n : ‖u_st‖ = 1 := by simpa using hu_st_sp
    have hstar_S : ∀ {ω : ℂ}, ‖ω‖ = 1 → ω • (Polynomial.aeval T Q) x ∈ posOrbitClosure T x →
        u_st * ω ∈ posUnitStabilizer T x := fun {ω} hω_n hω_m ↦ by
      refine ⟨by rw [norm_mul, hu_st_n, hω_n, mul_one], isClosed_closure.mem_of_tendsto
        ((hφ_l.mul tendsto_const_nhds).smul (tendsto_of_mem_ball_inv_succ hR_s hφ_m))
        (Filter.Eventually.of_forall fun j ↦ ?_)⟩
      dsimp only [Function.comp_apply]
      have heq : (u_s (φ j) * ω) • (Polynomial.aeval T (R_s (φ j) * Q)) x =
          u_s (φ j) • (Polynomial.aeval T (R_s (φ j))) (ω • (Polynomial.aeval T Q) x) := by
        rw [mul_smul, map_mul, mul_apply_eq_comp, map_smul]
      rw [heq]; exact haeval_F₀ (R_s (φ j)) (hu_m (φ j)) _ hω_m
    have hu_st_ne : u_st ≠ 0 := norm_ne_zero_iff.mp (hu_st_n ▸ one_ne_zero)
    have hω₂_ne : ω₂ ≠ 0 := norm_ne_zero_iff.mp (h₂_n ▸ one_ne_zero)
    have hmul := hS_div (hstar_S h₁_n h₁_m) (hstar_S h₂_n h₂_m)
    have hsimp : (u_st * ω₂)⁻¹ * (u_st * ω₁) = ω₂⁻¹ * ω₁ := by field_simp [hu_st_ne, hω₂_ne]
    have hpow1 := hS_tors (hsimp ▸ hmul)
    rw [mul_pow, inv_pow] at hpow1; exact (eq_of_inv_mul_eq_one hpow1).symm
  let G : {Q : Polynomial ℂ // Q ≠ 0} → ℂ :=
    fun Q ↦ (Classical.choose (hex_unit ((Polynomial.aeval T Q.1) x))) ^ m
  have hG_eq : ∀ (Q : {Q : Polynomial ℂ // Q ≠ 0}) {ω : ℂ},
      ‖ω‖ = 1 → ω • (Polynomial.aeval T Q.1) x ∈ posOrbitClosure T x → G Q = ω ^ m :=
    fun Q {ω} hω1 hωm ↦ by
      have hs := Classical.choose_spec (hex_unit ((Polynomial.aeval T Q.1) x))
      exact huniq Q.2 hs.1 hs.2 hω1 hωm
  refine ⟨G, fun Q ↦ by simp [G, (Classical.choose_spec (hex_unit ((Polynomial.aeval T Q.1) x))).1],
    fun {r} hr θ Q ↦ ?_, fun Q_s hQ_lim ↦ ?_, ?_⟩
  · obtain ⟨ω, hω1, hωm⟩ := hex_unit ((Polynomial.aeval T Q.1) x)
    let ω' : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * ω
    have hω'1 : ‖ω'‖ = 1 := by
      rw [norm_mul, show ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 by
        simpa using Complex.norm_exp_ofReal_mul_I (-θ), hω1, mul_one]
    have hω'm : ω' • (Polynomial.aeval T
        ((Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)) • Q.1)) x ∈ posOrbitClosure T x := by
      have hexp_c : Complex.exp (-(θ : ℂ) * Complex.I) * ω *
          (Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)) = (r : ℂ) * ω := by
        calc Complex.exp (-(θ : ℂ) * Complex.I) * ω *
              (Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ))
          _ = (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((r : ℂ) * ω) := by ring
          _ = (r : ℂ) * ω := by
              rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
                Complex.exp_zero, one_mul]
      rw [map_smul, smul_apply, smul_smul, hexp_c, ← smul_smul]; exact hpos_smul hr hωm
    rw [hG_eq _ hω'1 hω'm, hG_eq Q hω1 hωm]
    simp only [ω', mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
  · choose ω_s hω_n hω_m using fun k ↦ hex_unit ((Polynomial.aeval T (Q_s k).1) x)
    refine tendsto_of_sphere_pow hω_n (fun k ↦ hG_eq (Q_s k) (hω_n k) (hω_m k))
      fun ψ ω_st hψ hω_st hψ_lim ↦ hS_tors ⟨hω_st, ?_⟩
    exact isClosed_closure.mem_of_tendsto (hψ_lim.smul (hQ_lim.comp hψ.tendsto_atTop))
      (Filter.Eventually.of_forall fun l ↦ hω_m (ψ l))
  · rw [continuous_iff_continuousAt]; intro z₀
    rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]; intro z_s hz_lim
    choose ω_s hω_n hω_m using fun k ↦
      hex_unit ((Polynomial.aeval T (Polynomial.X - Polynomial.C (z_s k))) x)
    refine tendsto_of_sphere_pow hω_n (fun k ↦ hG_eq _ (hω_n k) (hω_m k))
      fun ψ ω_st hψ hω_st hψ_lim ↦ (hG_eq _ hω_st ?_).symm
    have haeval_sub : ∀ w : ℂ,
        (Polynomial.aeval T (Polynomial.X - Polynomial.C w)) x = T x - w • x := fun w ↦ by
      simp [Algebra.algebraMap_eq_smul_one]
    have hv_lim : Filter.Tendsto
        (fun l : ℕ ↦ (Polynomial.aeval T (Polynomial.X - Polynomial.C (z_s (ψ l)))) x)
        Filter.atTop (nhds ((Polynomial.aeval T (Polynomial.X - Polynomial.C z₀)) x)) := by
      simp only [haeval_sub]
      exact tendsto_const_nhds.sub ((hz_lim.comp hψ.tendsto_atTop).smul tendsto_const_nhds)
    exact isClosed_closure.mem_of_tendsto (hψ_lim.smul hv_lim)
      (Filter.Eventually.of_forall fun l ↦ hω_m (ψ l))

private lemma false_of_posUnitStabilizer_torsion {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c)
    {x : X} (hx : IsSupercyclicVector T x) {m : ℕ} (hm1 : 1 ≤ m)
    (hS_div : ∀ {ω₁ ω₂ : ℂ}, ω₁ ∈ posUnitStabilizer T x → ω₂ ∈ posUnitStabilizer T x →
      ω₂⁻¹ * ω₁ ∈ posUnitStabilizer T x)
    (hS_tors : ∀ {ω : ℂ}, ω ∈ posUnitStabilizer T x → ω ^ m = 1) : False := by
  obtain ⟨G, hG_norm, hG_polar, hG_lim_one, hf_cont⟩ :=
    exists_polyPhasePower hspec hx hS_div hS_tors
  let f : ℂ → ℂ := fun z ↦ G ⟨Polynomial.X - Polynomial.C z, Polynomial.X_sub_C_ne_zero z⟩
  let P_aux : ℝ → ℝ → Polynomial ℂ :=
    fun r θ ↦ 1 - Polynomial.C ((r : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I)) * Polynomial.X
  have hP_ne : ∀ r θ : ℝ, P_aux r θ ≠ 0 := fun r θ h0 ↦ by
    have hc0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0; simp [P_aux] at hc0
  have hex_R : ∃ R : ℝ, 0 < R ∧ ∀ θ : ℝ, ‖G ⟨P_aux R θ, hP_ne R θ⟩ - 1‖ < 1 / 4 := by
    by_contra hno; push Not at hno
    choose θ_s hθ_s using fun k : ℕ ↦ hno ((k : ℝ) + 1) (by positivity)
    have hlim_P : Filter.Tendsto
        (fun k : ℕ ↦ (Polynomial.aeval T (P_aux ((k : ℝ) + 1) (θ_s k))) x)
        Filter.atTop (nhds x) := by
      have heq : ∀ k : ℕ, (Polynomial.aeval T (P_aux ((k : ℝ) + 1) (θ_s k))) x =
          x - (((((k : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Complex.exp (-(θ_s k : ℂ) * Complex.I)) • T x :=
        fun k ↦ by dsimp only [P_aux]; simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
      simp_rw [heq]
      have hn0 : Filter.Tendsto (fun k : ℕ ↦ ‖(((((k : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
          Complex.exp (-(θ_s k : ℂ) * Complex.I)) • T x‖) Filter.atTop (nhds 0) := by
        have hbnd : ∀ k : ℕ, ‖(((((k : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
            Complex.exp (-(θ_s k : ℂ) * Complex.I)) • T x‖ = (1 / ((k : ℝ) + 1)) * ‖T x‖ :=
          fun k ↦ by
            have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [norm_smul, norm_mul, norm_inv, show ‖Complex.exp (-(θ_s k : ℂ) * Complex.I)‖ = 1 by
              simpa using Complex.norm_exp_ofReal_mul_I (-θ_s k), mul_one, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, one_div]
        simp_rw [hbnd]
        simpa only [zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x := ‖T x‖))
      simpa using tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hn0)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (hG_lim_one (fun k ↦ ⟨P_aux ((k : ℝ) + 1) (θ_s k), hP_ne _ _⟩) hlim_P) (1 / 4) (by norm_num)
    have hlt := hK K le_rfl; rw [Complex.dist_eq] at hlt; linarith [hθ_s K]
  obtain ⟨R, hR_pos, hR_close⟩ := hex_R
  let u : ℝ → ℂ := fun θ ↦ G ⟨P_aux R θ, hP_ne R θ⟩
  have hu_per : ∀ θ : ℝ, u (θ + 2 * Real.pi) = u θ := fun θ ↦ by
    have hexp : Complex.exp (-((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [show -((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(θ : ℂ) * Complex.I - (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    exact congrArg G (Subtype.ext (by dsimp only [P_aux]; rw [hexp]))
  have hf_polar : ∀ θ : ℝ, f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(m : ℂ) * ((θ + Real.pi : ℝ) : ℂ) * Complex.I) * u θ := fun θ ↦ by
    have hpoly_eq : Polynomial.X - Polynomial.C ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (R : ℂ)) • P_aux R θ := by
      have hexp_pi : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (R : ℂ) =
          -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hcancel : -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((R : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I)) = -1 := by
        calc -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((R : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I))
          _ = -((R : ℂ) * (R : ℂ)⁻¹) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
          _ = -1 := by
              rw [mul_inv_cancel₀ hRc, ← Complex.exp_add,
                show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
                Complex.exp_zero, mul_one]
      dsimp only [P_aux]
      rw [hexp_pi, Polynomial.smul_eq_C_mul, mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul,
        hcancel]
      simp only [map_neg, map_one]; ring
    have hsub_eq : (⟨Polynomial.X - Polynomial.C ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)),
        Polynomial.X_sub_C_ne_zero _⟩ : {Q : Polynomial ℂ // Q ≠ 0}) =
        ⟨(Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (R : ℂ)) • P_aux R θ,
          smul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
            (Complex.ofReal_ne_zero.mpr hR_pos.ne')) (hP_ne R θ)⟩ := Subtype.ext hpoly_eq
    simpa only [f, u, hsub_eq] using hG_polar hR_pos (θ + Real.pi) ⟨P_aux R θ, hP_ne R θ⟩
  exact false_of_unit_circle_homotopy hm1 hf_cont (fun _ ↦ hG_norm _) (fun _ ↦ hG_norm _)
    hR_close hu_per hf_polar

/-- León-Saavedra--Müller Positive Supercyclicity Theorem: on a complex normed space $X$, if the
Banach transpose of $T : X \to_L[\mathbb{C}] X$ has no eigenvalues, then $x \in X$ is supercyclic
for $T$ if and only if $\{a \cdot (T^n)(x) \mid a \in (0, \infty),\; n \in \mathbb{N}\}$ is dense
in $X$. -/
theorem isSupercyclicVector_iff_dense_pos_orbit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hspec : ∀ c : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).toLinearMap c)
    {x : X} :
    IsSupercyclicVector T x ↔
      Dense {y : X | ∃ (a : ℝ) (n : ℕ), 0 < a ∧ (a : ℂ) • (T ^ n) x = y} := by
  refine ⟨fun hx ↦ ?_, fun hd ↦ isSupercyclicVector_iff.mpr ?_⟩
  · rcases posOrbitClosure_eq_univ_or_torsion hx with h_univ | ⟨m, hm1, hS_div, hS_tors⟩
    · exact dense_iff_closure_eq.mpr h_univ
    · exact False.elim (false_of_posUnitStabilizer_torsion hspec hx hm1 hS_div hS_tors)
  · refine hd.mono ?_; rintro _ ⟨a, n, _, rfl⟩; exact ⟨(a : ℂ), n, rfl⟩

end PositiveSupercyclicity

end Dynamics
