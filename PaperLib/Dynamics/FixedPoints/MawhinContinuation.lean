module

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import PaperLib.Dynamics.FixedPoints.EuclideanDegree
public import PaperLib.Dynamics.FixedPoints.Linearization

/-!
# Mawhin Coincidence Degree Continuation Theorem

This module formalizes Mawhin's coincidence degree continuation theorem for semilinear operator
equations $L x = N x$ in real normed vector spaces, reducing existence of a solution in the
closure of a bounded open set $\Omega$ to a priori bounds along the homotopy $L x = \lambda N x$
($\lambda \in (0, 1)$), boundary non-degeneracy $N x \notin \mathrm{range}(L)$ on
$\ker(L) \cap \partial \Omega$, and non-vanishing finite-dimensional Brouwer degree of
$J \circ Q \circ N|_{\ker(L)}$ on $\ker(L) \cap \Omega$.

## Main declarations

- `Dynamics.FredholmZeroDecomposition`: index-zero Fredholm decomposition of a linear operator
  $L : \mathrm{dom}(L) \to W$ ($\mathrm{dom}(L) \le Z$), bundling continuous linear
  projectors $P, Q$, finite-dimensional $\ker(L)$, generalized inverse $K_P$, and a continuous
  linear equivalence $J : \mathrm{range}(Q) \simeq_L \ker(L)$.
- `Dynamics.IsLCompactOn`: $L$-compactness of a nonlinear operator $N : Z \to W$ on a set
  $S \subseteq Z$.
- `Dynamics.mawhinHomotopy`, `Dynamics.mawhinOperator`, `Dynamics.mawhin_fixed_iff`:
  equivalence between $L x = \lambda N x$ and fixed points of
  $H(\lambda, x) = P x + J(Q(N x)) + \lambda K_P((I - Q)(N x))$.
- `Dynamics.mawhin_continuation`: Mawhin's coincidence degree continuation theorem proved
  unconditionally from `Dynamics.leraySchauderIndex`.
- `Dynamics.exists_fredholmZeroDecomposition_real`,
  `Dynamics.not_mawhin_continuation_of_mem_range_on_frontier`:
  non-vacuity and sharpness witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology Metric
open scoped Pointwise

section Definitions

universe u v

variable {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Index-zero Fredholm decomposition data for a linear operator `L : domL →ₗ[ℝ] W` defined on a
linear subspace `domL ≤ Z`, consisting of continuous linear projectors `P : Z →L[ℝ] Z` and
`Q : W →L[ℝ] W` onto `ker L` and a topological complement of `range L`, a generalized inverse
`K_P : LinearMap.range L → domL`, and a continuous linear equivalence
`J : LinearMap.range Q.toLinearMap ≃L[ℝ] LinearMap.ker L`. -/
structure FredholmZeroDecomposition {domL : Submodule ℝ Z} (L : domL →ₗ[ℝ] W) where
  /-- Continuous linear projector onto `ker L`. -/
  P : Z →L[ℝ] Z
  /-- Continuous linear projector whose kernel equals `range L`. -/
  Q : W →L[ℝ] W
  /-- Idempotence of `P`. -/
  P_proj : ∀ x : Z, P (P x) = P x
  /-- Idempotence of `Q`. -/
  Q_proj : ∀ y : W, Q (Q y) = Q y
  /-- Every value `P x` belongs to `domL`. -/
  P_mem_dom : ∀ x : Z, P x ∈ domL
  /-- Every value `P x` lies in `ker L`. -/
  L_P_eq_zero : ∀ x : Z, L ⟨P x, P_mem_dom x⟩ = 0
  /-- `P` fixes elements of `ker L`. -/
  P_eq_self_of_L_eq_zero : ∀ x : domL, L x = 0 → P x.1 = x.1
  /-- Kernel of `Q` equals `range L`. -/
  ker_Q_eq_range : ∀ y : W, Q y = 0 ↔ y ∈ LinearMap.range L
  /-- Finite dimensionality of `ker L`. -/
  finiteDimensional_ker : FiniteDimensional ℝ (LinearMap.ker L)
  /-- Generalized inverse `K_P : LinearMap.range L → domL` of `L` on `ker P`. -/
  KP : LinearMap.range L → domL
  /-- `KP` is continuous on `LinearMap.range L`. -/
  continuous_KP : Continuous KP
  /-- `KP` maps into `ker P`. -/
  P_KP_eq_zero : ∀ y : LinearMap.range L, P (KP y).1 = 0
  /-- Right inverse property `L (KP y) = y`. -/
  L_KP_eq : ∀ y : LinearMap.range L, L (KP y) = y.1
  /-- Left inverse property `KP (L x) = x - P x` on `domL`. -/
  KP_L_eq_sub_P : ∀ x : domL, (KP ⟨L x, x, rfl⟩).1 = x.1 - P x.1
  /-- Continuous linear equivalence between `range Q` and `ker L`. -/
  J : LinearMap.range Q.toLinearMap ≃L[ℝ] LinearMap.ker L

namespace FredholmZeroDecomposition

variable {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W} (D : FredholmZeroDecomposition L)

/-- Auxiliary projection `(I - Q) y = y - Q y` into `LinearMap.range L`. -/
def projRange (y : W) : LinearMap.range L :=
  ⟨y - D.Q y, (D.ker_Q_eq_range (y - D.Q y)).mp (by simp [D.Q_proj])⟩

/-- Definitional equality for `FredholmZeroDecomposition.projRange`. -/
theorem projRange_def (y : W) :
    D.projRange y = ⟨y - D.Q y, (D.ker_Q_eq_range (y - D.Q y)).mp (by simp [D.Q_proj])⟩ :=
  rfl

/-- Underlying vector of `FredholmZeroDecomposition.projRange y`. -/
@[simp]
theorem coe_projRange (y : W) : (D.projRange y : W) = y - D.Q y := rfl

/-- Projection `Q y` viewed as an element of `LinearMap.range Q.toLinearMap`. -/
def projCoker (y : W) : LinearMap.range D.Q.toLinearMap :=
  ⟨D.Q y, y, rfl⟩

/-- Definitional equality for `FredholmZeroDecomposition.projCoker`. -/
theorem projCoker_def (y : W) : D.projCoker y = ⟨D.Q y, y, rfl⟩ := rfl

/-- Underlying vector of `FredholmZeroDecomposition.projCoker y`. -/
@[simp]
theorem coe_projCoker (y : W) : (D.projCoker y : W) = D.Q y := rfl

/-- `P` fixes `u.1.1` for any `u : LinearMap.ker L`. -/
@[simp]
theorem P_kerToZ (u : LinearMap.ker L) : D.P u.1.1 = u.1.1 :=
  D.P_eq_self_of_L_eq_zero u.1 u.2

/-- `P x` lifted to `LinearMap.ker L`. -/
def PToKer (x : Z) : LinearMap.ker L :=
  ⟨⟨D.P x, D.P_mem_dom x⟩, D.L_P_eq_zero x⟩

/-- Definitional equality for `FredholmZeroDecomposition.PToKer`. -/
theorem PToKer_def (x : Z) :
    D.PToKer x = ⟨⟨D.P x, D.P_mem_dom x⟩, D.L_P_eq_zero x⟩ := rfl

/-- Underlying vector of `FredholmZeroDecomposition.PToKer x`. -/
@[simp]
theorem coe_PToKer (x : Z) : (D.PToKer x).1.1 = D.P x := rfl

end FredholmZeroDecomposition

/-- A map `N : Z → W` is `L`-compact on `S ⊆ Z` (with respect to `D : FredholmZeroDecomposition L`)
if `N` is continuous on `S`, `Q (N '' S)` is bounded, and `x ↦ (D.KP (D.projRange (N x))).1` is
continuous on `S` with relatively compact image. -/
def IsLCompactOn {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (S : Set Z) : Prop :=
  ContinuousOn N S ∧
  Bornology.IsBounded (D.Q '' (N '' S)) ∧
  ContinuousOn (fun x ↦ (D.KP (D.projRange (N x))).1) S ∧
  IsCompact (closure ((fun x ↦ (D.KP (D.projRange (N x))).1) '' S))

/-- Definitional equality for `Dynamics.IsLCompactOn`. -/
theorem isLCompactOn_def {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (S : Set Z) :
    IsLCompactOn D N S =
      (ContinuousOn N S ∧
       Bornology.IsBounded (D.Q '' (N '' S)) ∧
       ContinuousOn (fun x ↦ (D.KP (D.projRange (N x))).1) S ∧
       IsCompact (closure ((fun x ↦ (D.KP (D.projRange (N x))).1) '' S))) :=
  rfl

/-- Characterization of `Dynamics.IsLCompactOn`. -/
@[simp, grind =]
theorem isLCompactOn_iff {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (S : Set Z) :
    IsLCompactOn D N S ↔
      ContinuousOn N S ∧
      Bornology.IsBounded (D.Q '' (N '' S)) ∧
      ContinuousOn (fun x ↦ (D.KP (D.projRange (N x))).1) S ∧
      IsCompact (closure ((fun x ↦ (D.KP (D.projRange (N x))).1) '' S)) :=
  Iff.rfl

/-- Mawhin's homotopy operator
`H(lam, x) = P x + J (Q (N x)) + lam • K_P ((I - Q) (N x))` on `Z`. -/
def mawhinHomotopy {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (lam : ℝ) (x : Z) : Z :=
  D.P x + (D.J (D.projCoker (N x))).1.1 + lam • (D.KP (D.projRange (N x))).1

/-- Definitional equality for `Dynamics.mawhinHomotopy`. -/
theorem mawhinHomotopy_def {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) :
    mawhinHomotopy D N =
      fun lam x ↦ D.P x + (D.J (D.projCoker (N x))).1.1 + lam • (D.KP (D.projRange (N x))).1 :=
  rfl

/-- Pointwise evaluation of `Dynamics.mawhinHomotopy`. -/
@[simp]
theorem mawhinHomotopy_apply {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (lam : ℝ) (x : Z) :
    mawhinHomotopy D N lam x =
      D.P x + (D.J (D.projCoker (N x))).1.1 + lam • (D.KP (D.projRange (N x))).1 :=
  rfl

/-- Mawhin's fixed-point operator `M(x) = P x + J (Q (N x)) + K_P ((I - Q) (N x))` (`lam = 1`). -/
def mawhinOperator {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (x : Z) : Z :=
  mawhinHomotopy D N 1 x

/-- Definitional equality for `Dynamics.mawhinOperator`. -/
theorem mawhinOperator_def {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) :
    mawhinOperator D N = fun x ↦ mawhinHomotopy D N 1 x :=
  rfl

/-- Pointwise evaluation of `Dynamics.mawhinOperator`. -/
@[simp]
theorem mawhinOperator_apply {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) (x : Z) :
    mawhinOperator D N x =
      D.P x + (D.J (D.projCoker (N x))).1.1 + (D.KP (D.projRange (N x))).1 := by
  simp only [mawhinOperator, mawhinHomotopy_apply, one_smul]

/-- Fundamental equivalence between fixed points of `mawhinHomotopy D N lam` and solutions of
`L x = lam • N x` for any `lam ≠ 0`. -/
theorem mawhin_fixed_iff {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) (N : Z → W) {lam : ℝ} (hlam : lam ≠ 0) (x : Z) :
    mawhinHomotopy D N lam x = x ↔ ∃ hx : x ∈ domL, L ⟨x, hx⟩ = lam • N x := by
  constructor
  · intro hfix
    have hx_mem : x ∈ domL := by
      have h1 : D.P x ∈ domL := D.P_mem_dom x
      have h2 : (D.J (D.projCoker (N x))).1.1 ∈ domL := (D.J (D.projCoker (N x))).1.2
      have h3 : (D.KP (D.projRange (N x))).1 ∈ domL := (D.KP (D.projRange (N x))).2
      rw [← hfix]
      exact domL.add_mem (domL.add_mem h1 h2) (domL.smul_mem lam h3)
    refine ⟨hx_mem, ?_⟩
    have h1 : D.P x + (D.J (D.projCoker (N x))).1.1 = D.P x := by
      have h0 : D.P (mawhinHomotopy D N lam x) =
          D.P x + (D.J (D.projCoker (N x))).1.1 := by
        rw [mawhinHomotopy_apply, D.P.map_add, D.P.map_add, D.P.map_smul,
          D.P_proj, D.P_kerToZ, D.P_KP_eq_zero, smul_zero, add_zero]
      rw [hfix] at h0
      exact h0.symm
    have hJ_zero : (D.J (D.projCoker (N x))).1.1 = 0 := add_eq_left.mp h1
    have hQ_zero : D.Q (N x) = 0 := by
      have hsub : D.J (D.projCoker (N x)) = 0 := Subtype.ext (Subtype.ext hJ_zero)
      have h0 : D.projCoker (N x) = 0 := D.J.injective (by simpa using hsub)
      exact congrArg Subtype.val h0
    have h_elem : (⟨x, hx_mem⟩ : domL) =
        ⟨D.P x, D.P_mem_dom x⟩ + (D.J (D.projCoker (N x))).1 +
          lam • D.KP (D.projRange (N x)) :=
      Subtype.ext hfix.symm
    calc
      L ⟨x, hx_mem⟩
          = L ⟨D.P x, D.P_mem_dom x⟩ + L (D.J (D.projCoker (N x))).1 +
              lam • L (D.KP (D.projRange (N x))) := by
            rw [h_elem, map_add, map_add, map_smul]
      _ = 0 + 0 + lam • (N x - D.Q (N x)) := by
            rw [D.L_P_eq_zero x, (D.J (D.projCoker (N x))).2, D.L_KP_eq, D.coe_projRange]
      _ = lam • N x := by simp [hQ_zero]
  · rintro ⟨hx_mem, hLx⟩
    have hQ_zero : D.Q (N x) = 0 := by
      have hQN : D.Q (lam • N x) = 0 := by
        rw [← hLx]
        exact (D.ker_Q_eq_range (L ⟨x, hx_mem⟩)).mpr ⟨⟨x, hx_mem⟩, rfl⟩
      rw [D.Q.map_smul, smul_eq_zero] at hQN
      exact hQN.resolve_left hlam
    have hJ_zero : (D.J (D.projCoker (N x))).1.1 = 0 := by
      have h0 : D.projCoker (N x) = 0 := Subtype.ext hQ_zero
      simp [h0]
    have hKP : (D.KP (D.projRange (N x))).1 = lam⁻¹ • (x - D.P x) := by
      have h_smul_L : L (lam⁻¹ • ⟨x, hx_mem⟩) = lam⁻¹ • L ⟨x, hx_mem⟩ :=
        L.map_smul lam⁻¹ ⟨x, hx_mem⟩
      have h_eq : D.projRange (N x) =
          ⟨lam⁻¹ • L ⟨x, hx_mem⟩, ⟨lam⁻¹ • ⟨x, hx_mem⟩, h_smul_L⟩⟩ := by
        apply Subtype.ext
        simp [hQ_zero, hLx, smul_smul, inv_mul_cancel₀ hlam]
      have hKP_lin : (D.KP ⟨lam⁻¹ • L ⟨x, hx_mem⟩, ⟨lam⁻¹ • ⟨x, hx_mem⟩, h_smul_L⟩⟩).1 =
          lam⁻¹ • (x - D.P x) := by
        have h1 := D.KP_L_eq_sub_P (lam⁻¹ • ⟨x, hx_mem⟩)
        have hsub : (⟨L (lam⁻¹ • ⟨x, hx_mem⟩), ⟨lam⁻¹ • ⟨x, hx_mem⟩, rfl⟩⟩ :
            LinearMap.range L) =
            ⟨lam⁻¹ • L ⟨x, hx_mem⟩, ⟨lam⁻¹ • ⟨x, hx_mem⟩, h_smul_L⟩⟩ := by
          apply Subtype.ext
          exact h_smul_L
        rw [hsub] at h1
        simpa [D.P.map_smul, smul_sub] using h1
      rw [h_eq, hKP_lin]
    rw [mawhinHomotopy_apply, hJ_zero, hKP, add_zero, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      add_sub_cancel]

end Definitions

section ContinuationTheorem

universe u v

variable {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma leraySchauderIndex_eq_finiteDimFixedPointIndex_of_isIterateAdmissiblePair
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → V} {U : Set V} (hU_bdd : Bornology.IsBounded U)
    (hf : IsIterateAdmissiblePair 1 f U) :
    leraySchauderIndex f U = finiteDimFixedPointIndex f U := by
  have hf_comp : IsCompact (closure (f '' U)) := by
    have h_bdd : Bornology.IsBounded (f '' U) :=
      ((Metric.isCompact_of_isClosed_isBounded isClosed_closure
        hU_bdd.closure).image_of_continuousOn hf.continuousOn).isBounded.subset
          (image_mono subset_closure)
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure h_bdd.closure
  have hf_ls : IsCompactAdmissibleOn f U := by
    rw [isCompactAdmissibleOn_iff]
    refine ⟨hf.isOpen, hf.continuousOn.mono subset_closure, hf_comp, ?_⟩
    have h_eq : {x ∈ U | f x = x} = iterateFixedLocus 1 f U := by
      ext x
      simp only [mem_ofPred_eq, mem_iterateFixedLocus, iterate_one]
      exact ⟨fun ⟨hxU, hfx⟩ ↦ ⟨hfx, subset_closure hxU⟩,
        fun ⟨hfx, hxcl⟩ ↦ ⟨hf.subset ⟨hfx, hxcl⟩, hfx⟩⟩
    rw [h_eq]
    exact hf.isCompact
  rcases exists_isLeraySchauderApprox hf_ls with ⟨W₀, V₀, hV₀_fin, g, hA⟩
  have hA_top : IsLeraySchauderApprox f U W₀ (⊤ : Submodule ℝ V) f := by
    rw [isLeraySchauderApprox_iff] at hA ⊢
    refine ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, inferInstance,
      hf.continuousOn.mono (hA.2.2.2.1.trans subset_closure),
      fun _ _ ↦ trivial, fun x hx ↦ ?_⟩
    have hlt := hA.2.2.2.2.2.2.2 x hx
    rw [sub_self, norm_zero]
    exact lt_of_le_of_lt (norm_nonneg _) hlt
  rw [leraySchauderIndex_eq_of_approx hf_ls hA_top]
  let e : (⊤ : Submodule ℝ V) ≃L[ℝ] V :=
    (LinearEquiv.ofTop (⊤ : Submodule ℝ V) rfl).toContinuousLinearEquiv
  have h_top_eq : restrictToSubmodule (⊤ : Submodule ℝ V) f = e.symm ∘ f ∘ e := by
    ext x
    exact restrictToSubmodule_coe (g := f) (x := x) trivial
  have h_pre : (Subtype.val : (⊤ : Submodule ℝ V) → V) ⁻¹' W₀ = e ⁻¹' W₀ := rfl
  have hfW₀ : IsIterateAdmissiblePair 1 f W₀ := by
    refine ⟨hA.1, hf.continuousOn.mono (hA.2.2.2.1.trans subset_closure),
      fun x hx ↦ hA.2.2.1 ⟨hA.2.2.2.1 hx.2, hx.1⟩, ?_⟩
    have h_sub : iterateFixedLocus 1 f W₀ ⊆ iterateFixedLocus 1 f U :=
      fun x hx ↦ ⟨hx.1, subset_closure (hA.2.2.2.1 hx.2)⟩
    have h_cl : IsClosed (iterateFixedLocus 1 f W₀) := by
      have h_eq : iterateFixedLocus 1 f W₀ =
          closure W₀ ∩ {x : V | f x - x = 0} := by
        ext x
        simp only [mem_iterateFixedLocus, iterate_one, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]
        tauto
      rw [h_eq]
      have h_sub_cont : ContinuousOn (fun x : V ↦ f x - x) (closure W₀) :=
        (hf.continuousOn.mono (hA.2.2.2.1.trans subset_closure)).sub continuousOn_id
      exact h_sub_cont.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_singleton (x := (0 : V)))
    exact hf.isCompact.of_isClosed_subset h_cl h_sub
  rw [h_top_eq, h_pre]
  have hf_top : IsIterateAdmissiblePair 1 (e.symm ∘ f ∘ e) (e ⁻¹' W₀) := by
    rw [isIterateAdmissiblePair_iff, iterate_one]
    refine ⟨hfW₀.isOpen.preimage e.continuous,
      e.symm.continuous.continuousOn.comp
        (hfW₀.continuousOn.comp e.continuous.continuousOn (e.continuous.closure_preimage_subset W₀))
        (mapsTo_image _ _),
      fun x hx ↦ by
        have hfx : f (e x) = e x := by simpa using congrArg e hx.1
        exact hfW₀.subset ⟨hfx, e.continuous.closure_preimage_subset W₀ hx.2⟩,
      ?_⟩
    have h_eq : iterateFixedLocus 1 (e.symm ∘ f ∘ e) (e ⁻¹' W₀) =
        e ⁻¹' iterateFixedLocus 1 f W₀ := by
      ext x
      simp only [mem_iterateFixedLocus, iterate_one, mem_preimage, Function.comp_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa using congrArg e h1,
          e.continuous.closure_preimage_subset W₀ h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], (e.toHomeomorph.preimage_closure W₀).symm ▸ h2⟩⟩
    rw [h_eq]
    exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage hfW₀.isCompact
  have h_dold : finiteDimFixedPointIndex (e.symm ∘ (f ∘ e)) (e ⁻¹' W₀) =
      finiteDimFixedPointIndex ((f ∘ e) ∘ e.symm) W₀ :=
    finiteDimFixedPointIndex_comp_eq hf_top (by simpa [Function.comp_assoc] using hfW₀)
      (hfW₀.continuousOn.comp e.continuous.continuousOn (e.continuous.closure_preimage_subset W₀))
      e.symm.continuous.continuousOn
      (fun x hx ↦ by
        have hfx : f (e x) = e x := by simpa using congrArg e hx.1
        refine hfW₀.subset ⟨congrArg f hfx, ?_⟩
        change f (e x) ∈ closure W₀
        rw [hfx]
        exact e.continuous.closure_preimage_subset W₀ hx.2)
      (fun y hy ↦ by
        rw [mem_preimage, e.apply_symm_apply]
        exact hfW₀.subset hy)
  have h_comp1 : (e.symm ∘ f ∘ e) = (e.symm ∘ (f ∘ e)) := rfl
  have h_comp2 : ((f ∘ e) ∘ e.symm) = f := by
    ext x
    simp
  rw [h_comp1, h_dold, h_comp2]
  exact ((isFixedPointIndex_finiteDimFixedPointIndex V).excision hf hA.1
    (subset_closure.trans hA.2.2.2.1)
    fun x hx ↦ hA.2.2.1 ⟨hf.subset hx, hx.1⟩).symm

private lemma finiteDimFixedPointIndex_eq_brouwerDegree_displacement
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → V} {U : Set V} (hf : IsIterateAdmissiblePair 1 f U) :
    finiteDimFixedPointIndex f U =
      let : BrouwerDegreeTheory V :=
        PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
          (finiteDimEuclideanEquiv V).symm
      brouwerDegree (displacementMap f) U 0 := by
  let e := finiteDimEuclideanEquiv V
  let : BrouwerDegreeTheory V :=
    PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv e.symm
  rw [finiteDimFixedPointIndex_eq_of_cle e hf]
  change euclideanFixedPointIndex (Module.finrank ℝ V) (⇑e ∘ f ∘ ⇑e.symm) (⇑e.symm ⁻¹' U) =
    brouwerDegree (e.symm.symm ∘ displacementMap f ∘ e.symm) (e.symm ⁻¹' U)
      (e.symm.symm (0 : V))
  rw [brouwerDegree_euclideanSpace_eq]
  have h_conj : e.symm.symm ∘ displacementMap f ∘ e.symm = displacementMap (e ∘ f ∘ e.symm) := by
    ext y
    simp only [Function.comp_apply, displacementMap_apply, ContinuousLinearEquiv.symm_symm_apply,
      map_sub, ContinuousLinearEquiv.apply_symm_apply]
  have h_aff : affineShift (displacementMap (e ∘ f ∘ e.symm)) (e.symm.symm (0 : V)) =
      displacementMap (e ∘ f ∘ e.symm) := by
    rw [map_zero, affineShift_zero]
  have h_disp_inv : displacementMap (displacementMap (e ∘ f ∘ e.symm)) = e ∘ f ∘ e.symm :=
    displacementMap_involutive (e ∘ f ∘ e.symm)
  rw [h_conj, h_aff, brouwerTopologicalDegree_euclideanSpace_apply, h_disp_inv]

/-- **Mawhin's Coincidence Degree Continuation Theorem** (Gaines & Mawhin 1977, Theorem IV.13):
Let `L : domL →ₗ[ℝ] W` be equipped with an index-zero Fredholm decomposition
`D : FredholmZeroDecomposition L`, let `Ω ⊆ Z` be open and bounded, and let `N : Z → W` be
`L`-compact on `closure Ω`. Assume:
1. `L x ≠ lam • N x` for all `x ∈ domL` with `x.1 ∈ frontier Ω \ {u | L u = 0}` and `lam ∈ (0, 1)`;
2. `N u.1 ∉ LinearMap.range L` for all `u : LinearMap.ker L` with `u.1.1 ∈ frontier Ω`;
3. `brouwerDegree (fun u : LinearMap.ker L ↦ -D.J (D.projCoker (N u.1.1))) {u | u.1.1 ∈ Ω} 0 ≠ 0`
   (under the canonical `BrouwerDegreeTheory (LinearMap.ker L)` transferred from Euclidean space).

Then `L x = N x` admits at least one solution `x ∈ domL` with `x.1 ∈ closure Ω`. -/
theorem mawhin_continuation {domL : Submodule ℝ Z} {L : domL →ₗ[ℝ] W}
    (D : FredholmZeroDecomposition L) {N : Z → W} {Ω : Set Z}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hN_comp : IsLCompactOn D N (closure Ω))
    (h_apriori : ∀ (x : domL), x.1 ∈ frontier Ω → L x ≠ 0 →
      ∀ lam ∈ Ioo (0 : ℝ) 1, L x ≠ lam • N x.1)
    (h_ker : ∀ u : LinearMap.ker L, u.1.1 ∈ frontier Ω → N u.1.1 ∉ LinearMap.range L)
    (h_deg :
      have _hfin : FiniteDimensional ℝ (LinearMap.ker L) := D.finiteDimensional_ker
      let : BrouwerDegreeTheory (LinearMap.ker L) :=
        PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
          (finiteDimEuclideanEquiv (LinearMap.ker L)).symm
      brouwerDegree (fun u : LinearMap.ker L ↦ -D.J (D.projCoker (N u.1.1)))
        {u : LinearMap.ker L | u.1.1 ∈ Ω} 0 ≠ 0) :
    ∃ x : domL, x.1 ∈ closure Ω ∧ L x = N x.1 := by
  have _hfin : FiniteDimensional ℝ (LinearMap.ker L) := D.finiteDimensional_ker
  by_cases h_fr1 : ∃ x ∈ frontier Ω, mawhinHomotopy D N 1 x = x
  · rcases h_fr1 with ⟨x, hx_fr, hfix⟩
    have hx_sol := (mawhin_fixed_iff D N one_ne_zero x).mp hfix
    rcases hx_sol with ⟨hx_mem, hLx⟩
    exact ⟨⟨x, hx_mem⟩, frontier_subset_closure hx_fr, by simpa using hLx⟩
  push Not at h_fr1
  have h_no_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, mawhinHomotopy D N t x ≠ x := by
    intro t ⟨ht0, ht1⟩ x hx_fr hfix
    by_cases ht_zero : t = 0
    · subst ht_zero
      have hP_x : D.P x = x := by
        have h1 : D.P (mawhinHomotopy D N 0 x) =
            D.P x + (D.J (D.projCoker (N x))).1.1 := by
          rw [mawhinHomotopy_apply, zero_smul, add_zero, D.P.map_add, D.P_proj, D.P_kerToZ]
        have h2 : D.P x + (D.J (D.projCoker (N x))).1.1 = x := by
          simpa [mawhinHomotopy_apply] using hfix
        rw [hfix] at h1
        exact h1.trans h2
      have hx_dom : x ∈ domL := hP_x ▸ D.P_mem_dom x
      have hx_ker : L ⟨x, hx_dom⟩ = 0 := by
        have hsub : (⟨x, hx_dom⟩ : domL) = ⟨D.P x, D.P_mem_dom x⟩ := Subtype.ext hP_x.symm
        rw [hsub]
        exact D.L_P_eq_zero x
      let u : LinearMap.ker L := ⟨⟨x, hx_dom⟩, hx_ker⟩
      have hJ_zero : (D.J (D.projCoker (N x))).1.1 = 0 := by
        have h2 := hfix
        rw [mawhinHomotopy_apply, zero_smul, add_zero, hP_x] at h2
        exact add_eq_left.mp h2
      have hQ_zero : D.Q (N x) = 0 := by
        have hsub : D.J (D.projCoker (N x)) = 0 := Subtype.ext (Subtype.ext hJ_zero)
        exact congrArg Subtype.val (D.J.injective (by simpa using hsub))
      exact h_ker u hx_fr ((D.ker_Q_eq_range (N x)).mp hQ_zero)
    · by_cases ht_one : t = 1
      · exact h_fr1 x hx_fr (ht_one ▸ hfix)
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_one
        rcases (mawhin_fixed_iff D N ht_zero x).mp hfix with ⟨hx_dom, hLx⟩
        by_cases hLx0 : L ⟨x, hx_dom⟩ = 0
        · let u : LinearMap.ker L := ⟨⟨x, hx_dom⟩, hLx0⟩
          have hN0 : N x = 0 := by
            have : t • N x = 0 := hLx.symm.trans hLx0
            exact (smul_eq_zero.mp this).resolve_left ht_zero
          exact h_ker u hx_fr (hN0 ▸ (LinearMap.range L).zero_mem)
        · exact h_apriori ⟨x, hx_dom⟩ hx_fr hLx0 t ⟨ht_pos, ht_lt1⟩ hLx
  rcases hN_comp with ⟨hN_cont, hQN_bdd, hKP_cont, hKP_comp⟩
  let K : Z → Z := fun x ↦ (D.KP (D.projRange (N x))).1
  let F₀ : Z → LinearMap.ker L := fun x ↦ D.PToKer x + D.J (D.projCoker (N x))
  have hF₀_cont : ContinuousOn F₀ (closure Ω) := by
    have h1 : ContinuousOn D.PToKer (closure Ω) :=
      ((D.P.continuous.subtype_mk D.P_mem_dom).subtype_mk D.L_P_eq_zero).continuousOn
    have h_proj_cont : ContinuousOn (fun x ↦ D.projCoker (N x)) (closure Ω) :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((D.Q.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hN_cont)).subtype_mk
          fun x ↦ ⟨N x.1, rfl⟩)
    have h2 : ContinuousOn (fun x ↦ D.J (D.projCoker (N x))) (closure Ω) :=
      D.J.continuous.continuousOn.comp h_proj_cont (mapsTo_image _ _)
    exact h1.add h2
  have hF₀_bdd : Bornology.IsBounded (F₀ '' closure Ω) := by
    have h1 : Bornology.IsBounded (D.PToKer '' closure Ω) := by
      have hP_bdd : Bornology.IsBounded (D.P '' closure Ω) :=
        D.P.lipschitzWith.isBounded_image hΩ_bdd.closure
      obtain ⟨C, hC⟩ := hP_bdd.exists_norm_le
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hC (D.P x) ⟨x, hx, rfl⟩
    have h2 : Bornology.IsBounded ((fun x ↦ D.J (D.projCoker (N x))) '' closure Ω) := by
      obtain ⟨C, hC⟩ := hQN_bdd.exists_norm_le
      refine isBounded_iff_forall_norm_le.mpr
        ⟨‖D.J.toContinuousLinearMap‖ * max C 0, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      calc
        ‖D.J (D.projCoker (N x))‖
            ≤ ‖D.J.toContinuousLinearMap‖ * ‖D.projCoker (N x)‖ :=
              D.J.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖D.J.toContinuousLinearMap‖ * max C 0 := by
              gcongr
              exact (hC (D.Q (N x)) ⟨N x, ⟨x, hx, rfl⟩, rfl⟩).trans (le_max_left _ _)
    have h_sub : F₀ '' closure Ω ⊆
        (D.PToKer '' closure Ω) + ((fun x ↦ D.J (D.projCoker (N x))) '' closure Ω) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨D.PToKer x, ⟨x, hx, rfl⟩, D.J (D.projCoker (N x)), ⟨x, hx, rfl⟩, rfl⟩
    exact (h1.add h2).subset h_sub
  have hF₀_comp : IsCompact (closure (F₀ '' closure Ω)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hF₀_bdd.closure
  let ι : LinearMap.ker L → Z := fun u ↦ u.1.1
  have hι_cont : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hιF₀_comp : IsCompact (closure ((ι ∘ F₀) '' closure Ω)) := by
    have h_eq : (ι ∘ F₀) '' closure Ω = ι '' (F₀ '' closure Ω) := image_comp ι F₀ (closure Ω)
    rw [h_eq]
    have h_img_comp : IsCompact (ι '' closure (F₀ '' closure Ω)) := hF₀_comp.image hι_cont
    exact h_img_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) h_img_comp.isClosed)
  have hH_cont : ContinuousOn (fun p : ℝ × Z ↦ mawhinHomotopy D N p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closure Ω) := by
    have h1 : ContinuousOn (fun p : ℝ × Z ↦ (ι ∘ F₀) p.2) (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      (hι_cont.continuousOn.comp hF₀_cont (mapsTo_image _ _)).comp
        continuousOn_snd (fun _ hp ↦ hp.2)
    have h2 : ContinuousOn (fun p : ℝ × Z ↦ p.1 • K p.2) (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      continuousOn_fst.smul (hKP_cont.comp continuousOn_snd (fun _ hp ↦ hp.2))
    exact h1.add h2
  have hH_comp : IsCompact (closure ((fun p : ℝ × Z ↦ mawhinHomotopy D N p.1 p.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Ω))) := by
    let S₁ : Set Z := closure ((ι ∘ F₀) '' closure Ω)
    let S₂ : Set Z := (fun p : ℝ × Z ↦ p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ closure (K '' closure Ω))
    have hS₂_comp : IsCompact S₂ :=
      (isCompact_Icc.prod hKP_comp).image (continuous_fst.smul continuous_snd)
    have h_sum_comp : IsCompact (S₁ + S₂) := hιF₀_comp.add hS₂_comp
    refine h_sum_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ h_sum_comp.isClosed)
    rintro _ ⟨⟨t, x⟩, ⟨ht, hxΩ⟩, rfl⟩
    refine ⟨(ι ∘ F₀) x, subset_closure ⟨x, subset_closure hxΩ, rfl⟩,
      t • K x, ⟨⟨t, K x⟩, ⟨ht, subset_closure ⟨x, subset_closure hxΩ, rfl⟩⟩, rfl⟩, rfl⟩
  have hH_adm : IsCompactAdmissibleHomotopyOn (mawhinHomotopy D N) Ω := by
    rw [isCompactAdmissibleHomotopyOn_iff]
    refine ⟨hΩ_open, hH_cont.mono (prod_mono Subset.rfl subset_closure), hH_comp, ?_⟩
    let K_tot : Set Z := closure Ω ∩
      closure ((fun p : ℝ × Z ↦ mawhinHomotopy D N p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ Ω))
    have hK_tot_comp : IsCompact K_tot :=
      hH_comp.of_isClosed_subset (isClosed_closure.inter isClosed_closure) inter_subset_right
    let P_fix : Set (ℝ × Z) :=
      {p : ℝ × Z | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ K_tot ∧ mawhinHomotopy D N p.1 p.2 = p.2}
    have h_sub_cont : ContinuousOn (fun p : ℝ × Z ↦ mawhinHomotopy D N p.1 p.2 - p.2)
        (Icc (0 : ℝ) 1 ×ˢ K_tot) :=
      (hH_cont.mono (prod_mono Subset.rfl inter_subset_left)).sub continuousOn_snd
    have h_closed : IsClosed P_fix := by
      have h_eq : P_fix =
          (Icc (0 : ℝ) 1 ×ˢ K_tot) ∩
            {p : ℝ × Z | mawhinHomotopy D N p.1 p.2 - p.2 = 0} := by
        ext p
        simp only [P_fix, mem_ofPred_eq, mem_inter_iff, mem_prod, sub_eq_zero]
        tauto
      rw [h_eq]
      exact h_sub_cont.preimage_isClosed_of_isClosed (isCompact_Icc.prod hK_tot_comp).isClosed
        (isClosed_singleton (x := (0 : Z)))
    have hP_comp : IsCompact P_fix :=
      (isCompact_Icc.prod hK_tot_comp).of_isClosed_subset h_closed fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    have h_img_eq : Prod.snd '' P_fix =
        {x ∈ Ω | ∃ t ∈ Icc (0 : ℝ) 1, mawhinHomotopy D N t x = x} := by
      ext x
      simp only [mem_image, P_fix, K_tot, mem_ofPred_eq, mem_inter_iff, Prod.exists,
        exists_eq_right]
      constructor
      · rintro ⟨t, ht, ⟨hx_cl, _⟩, hfix⟩
        have hxΩ : x ∈ Ω := by
          by_contra hxΩ
          exact h_no_fr t ht x ⟨hx_cl, by rwa [hΩ_open.interior_eq]⟩ hfix
        exact ⟨hxΩ, t, ht, hfix⟩
      · rintro ⟨hxΩ, t, ht, hfix⟩
        refine ⟨t, ht, ⟨subset_closure hxΩ, ?_⟩, hfix⟩
        rw [← hfix]
        exact subset_closure ⟨⟨t, x⟩, ⟨ht, hxΩ⟩, rfl⟩
    rw [← h_img_eq]
    exact hP_comp.image continuous_snd
  have h_hom := leraySchauderIndex_homotopy hH_adm
  let U₀ : Set (LinearMap.ker L) := {u : LinearMap.ker L | u.1.1 ∈ Ω}
  have hU₀_open : IsOpen U₀ := hΩ_open.preimage hι_cont
  have hU₀_bdd : Bornology.IsBounded U₀ := by
    obtain ⟨C, hC⟩ := hΩ_bdd.exists_norm_le
    exact isBounded_iff_forall_norm_le.mpr ⟨C, fun u hu ↦ hC u.1.1 hu⟩
  have h_cl_U₀ : closure U₀ ⊆ ι ⁻¹' closure Ω := hι_cont.closure_preimage_subset Ω
  have h_fr_U₀ : frontier U₀ ⊆ ι ⁻¹' frontier Ω := by
    intro u ⟨hu_cl, hu_int⟩
    refine ⟨h_cl_U₀ hu_cl, ?_⟩
    rw [hΩ_open.interior_eq]
    rw [hU₀_open.interior_eq] at hu_int
    exact hu_int
  have hF₀ι_adm : IsIterateAdmissiblePair 1 (F₀ ∘ ι) U₀ := by
    rw [isIterateAdmissiblePair_iff, iterate_one]
    refine ⟨hU₀_open, hF₀_cont.comp hι_cont.continuousOn h_cl_U₀, ?_, ?_⟩
    · intro u ⟨hfix, hu_cl⟩
      by_contra huU₀
      have hu_fr : u.1.1 ∈ frontier Ω := h_fr_U₀ ⟨hu_cl, by rwa [hU₀_open.interior_eq]⟩
      have h0_fix : mawhinHomotopy D N 0 u.1.1 = u.1.1 := by
        have hval := congrArg (fun v : LinearMap.ker L ↦ v.1.1) hfix
        simpa [F₀, ι] using hval
      exact h_no_fr 0 ⟨le_rfl, zero_le_one⟩ u.1.1 hu_fr h0_fix
    · have h_closed : IsClosed (iterateFixedLocus 1 (F₀ ∘ ι) U₀) := by
        have h_eq : iterateFixedLocus 1 (F₀ ∘ ι) U₀ =
            closure U₀ ∩ {u : LinearMap.ker L | (F₀ ∘ ι) u - u = 0} := by
          ext u
          simp only [mem_iterateFixedLocus, iterate_one, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]
          tauto
        rw [h_eq]
        have h_sub_cont : ContinuousOn (fun u : LinearMap.ker L ↦ (F₀ ∘ ι) u - u) (closure U₀) :=
          (hF₀_cont.comp hι_cont.continuousOn h_cl_U₀).sub continuousOn_id
        exact h_sub_cont.preimage_isClosed_of_isClosed isClosed_closure
          (isClosed_singleton (x := (0 : LinearMap.ker L)))
      exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure
        hU₀_bdd.closure).of_isClosed_subset h_closed (fun _ hu ↦ hu.2)
  have hF₀ι_ls : IsCompactAdmissibleOn (F₀ ∘ ι) U₀ := by
    have h_comp : IsCompact (closure ((F₀ ∘ ι) '' U₀)) := by
      have h_sub : (F₀ ∘ ι) '' U₀ ⊆ F₀ '' closure Ω := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u.1.1, subset_closure hu, rfl⟩
      exact hF₀_comp.of_isClosed_subset isClosed_closure (closure_mono h_sub)
    rw [isCompactAdmissibleOn_iff]
    refine ⟨hU₀_open, (hF₀_cont.comp hι_cont.continuousOn h_cl_U₀).mono subset_closure, h_comp, ?_⟩
    have h_eq : {u ∈ U₀ | (F₀ ∘ ι) u = u} = iterateFixedLocus 1 (F₀ ∘ ι) U₀ := by
      ext u
      simp only [mem_ofPred_eq, mem_iterateFixedLocus, iterate_one]
      exact ⟨fun ⟨huU, hfu⟩ ↦ ⟨hfu, subset_closure huU⟩,
        fun ⟨hfu, hucl⟩ ↦ ⟨hF₀ι_adm.subset ⟨hfu, hucl⟩, hfu⟩⟩
    rw [h_eq]
    exact hF₀ι_adm.isCompact
  have h_comp_idx : leraySchauderIndex (mawhinHomotopy D N 0) Ω =
      leraySchauderIndex (F₀ ∘ ι) U₀ := by
    have h0_eq : mawhinHomotopy D N 0 = ι ∘ F₀ := by
      ext x
      simp [mawhinHomotopy, F₀, ι]
    have h_inter1 : Ω ∩ F₀ ⁻¹' univ = Ω := by simp
    have h_inter2 : univ ∩ ι ⁻¹' Ω = U₀ := by
      ext u
      simp [U₀, ι]
    have h_fcomp : IsCompact (closure (F₀ '' (Ω ∩ F₀ ⁻¹' univ))) := by
      rw [h_inter1]
      exact hF₀_comp.of_isClosed_subset isClosed_closure (closure_mono (image_mono subset_closure))
    rw [h0_eq, ← h_inter1]
    have h_c := leraySchauderIndex_comp_eq hΩ_open isOpen_univ
      (hF₀_cont.mono subset_closure) hι_cont.continuousOn
      (h_inter1.symm ▸ h0_eq ▸ hH_adm.at_mem ⟨le_rfl, zero_le_one⟩)
      (h_inter2.symm ▸ hF₀ι_ls) h_fcomp
    rwa [h_inter2] at h_c
  have h_deg_eq : leraySchauderIndex (F₀ ∘ ι) U₀ =
      let : BrouwerDegreeTheory (LinearMap.ker L) :=
        PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
          (finiteDimEuclideanEquiv (LinearMap.ker L)).symm
      brouwerDegree (fun u : LinearMap.ker L ↦ -D.J (D.projCoker (N u.1.1))) U₀ 0 := by
    rw [leraySchauderIndex_eq_finiteDimFixedPointIndex_of_isIterateAdmissiblePair hU₀_bdd hF₀ι_adm,
      finiteDimFixedPointIndex_eq_brouwerDegree_displacement hF₀ι_adm]
    have h_fn : displacementMap (F₀ ∘ ι) =
        fun u : LinearMap.ker L ↦ -D.J (D.projCoker (N u.1.1)) := by
      ext u
      rw [displacementMap_apply]
      simp [F₀, ι]
    rw [h_fn]
  have h1_ne : leraySchauderIndex (mawhinHomotopy D N 1) Ω ≠ 0 := by
    rw [← h_hom, h_comp_idx]
    exact h_deg_eq ▸ h_deg
  rcases exists_fixedPoint_of_leraySchauderIndex_ne_zero
    (hH_adm.at_mem ⟨zero_le_one, le_rfl⟩) h1_ne with ⟨x, hxΩ, hfix⟩
  rcases (mawhin_fixed_iff D N one_ne_zero x).mp hfix with ⟨hx_mem, hLx⟩
  exact ⟨⟨x, hx_mem⟩, subset_closure hxΩ, by simpa using hLx⟩

end ContinuationTheorem

section NonvacuityAndSharpness

/-- Non-vacuity witness: the zero linear operator `L = 0 : ℝ →ₗ[ℝ] ℝ` admits a canonical
`FredholmZeroDecomposition` structure on `ℝ`. -/
theorem exists_fredholmZeroDecomposition_real :
    ∃ (domL : Submodule ℝ ℝ) (L : domL →ₗ[ℝ] ℝ), Nonempty (FredholmZeroDecomposition L) := by
  let eTop : (⊤ : Submodule ℝ ℝ) ≃L[ℝ] ℝ :=
    (LinearEquiv.ofTop (⊤ : Submodule ℝ ℝ) rfl).toContinuousLinearEquiv
  let eRange : LinearMap.range (ContinuousLinearMap.id ℝ ℝ).toLinearMap ≃L[ℝ] ℝ :=
    (LinearEquiv.ofTop (LinearMap.range (ContinuousLinearMap.id ℝ ℝ).toLinearMap)
      (LinearMap.range_eq_top.mpr fun y ↦ ⟨y, rfl⟩)).toContinuousLinearEquiv
  let eKer : LinearMap.ker (0 : (⊤ : Submodule ℝ ℝ) →ₗ[ℝ] ℝ) ≃L[ℝ] (⊤ : Submodule ℝ ℝ) :=
    (LinearEquiv.ofTop (LinearMap.ker (0 : (⊤ : Submodule ℝ ℝ) →ₗ[ℝ] ℝ))
      (LinearMap.ker_zero)).toContinuousLinearEquiv
  refine ⟨⊤, 0, ⟨{
    P := ContinuousLinearMap.id ℝ ℝ
    Q := ContinuousLinearMap.id ℝ ℝ
    P_proj := fun _ ↦ rfl
    Q_proj := fun _ ↦ rfl
    P_mem_dom := fun _ ↦ trivial
    L_P_eq_zero := fun _ ↦ rfl
    P_eq_self_of_L_eq_zero := fun _ _ ↦ rfl
    ker_Q_eq_range := fun y ↦
      ⟨fun hy ↦ ⟨0, by simpa using hy.symm⟩, fun ⟨_, hx⟩ ↦ by simpa using hx.symm⟩
    finiteDimensional_ker := inferInstance
    KP := fun _ ↦ 0
    continuous_KP := continuous_const
    P_KP_eq_zero := fun _ ↦ rfl
    L_KP_eq := fun y ↦ by
      rcases y with ⟨_, x, rfl⟩
      rfl
    KP_L_eq_sub_P := fun _ ↦ by simp
    J := eRange.trans (eTop.symm.trans eKer.symm)
  }⟩⟩

/-- Sharpness of the boundary condition `N u ∉ LinearMap.range L` on `ker L ∩ ∂Ω`: for `L = 0` on
`ℝ`, `Ω = (-1, 1)`, and `N(x) = 1` (so `N(x) ∈ range L` is violated on `∂Ω = {-1, 1}`, while
`L x ≠ lam • N x` holds for all `x ∈ ∂Ω` and `lam ∈ (0, 1)`), `L x = N x` has no solution. -/
theorem not_mawhin_continuation_of_mem_range_on_frontier :
    ∃ (N : ℝ → ℝ),
      (∀ x ∈ frontier (Ioo (-1 : ℝ) 1), ∀ lam ∈ Ioo (0 : ℝ) 1, (0 : ℝ) ≠ lam • N x) ∧
      ¬ ∃ x ∈ Ioo (-1 : ℝ) 1, (0 : ℝ) = N x := by
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro _ _ lam hlam h0
    dsimp only at h0
    rw [smul_eq_mul, mul_one] at h0
    exact hlam.1.ne h0
  · rintro ⟨_, _, h0⟩
    norm_num at h0

end NonvacuityAndSharpness

end Dynamics
