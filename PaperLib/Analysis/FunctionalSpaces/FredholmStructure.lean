module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Structural Properties of Fredholm Operators and Hyperplane Isomorphisms

This module extends the canonical Fredholm operator and index framework
(`ContinuousLinearMap.IsFredholm` and `ContinuousLinearMap.index`) with two classical structural
theorems for Banach spaces (Bühler–Salamon, *Functional Analysis*, Ch. 4; Conway, *A Course in
Functional Analysis*, Ch. XI):

1. **Invariance of reflexivity and separability under Fredholm operators**
   (`ContinuousLinearMap.IsFredholm.surjective_inclusionInDoubleDual_iff`,
   `ContinuousLinearMap.IsFredholm.separableSpace_iff`): if $T : X \to Y$ is a Fredholm operator
   between Banach spaces over $\mathbb{R}$ or $\mathbb{C}$, then $X$ and $Y$ share a common closed
   finite-codimensional subspace $M$ such that $X \simeq M \times \ker T$ and
   $Y \simeq M \times K$ with $\dim K = \dim \mathrm{coker}\, T < \infty$; consequently, $X$ is
   reflexive if and only if $Y$ is reflexive, and $X$ is separable if and only if $Y$ is separable.
2. **Hyperplane isomorphism and Fredholm index surjectivity TFAE**
   (`ContinuousLinearMap.tfae_hyperplane_isomorphic_and_fredholm_index`): for an
   infinite-dimensional real Banach space $X$, the following five conditions are equivalent:
   - $X \simeq X \times \mathbb{R}$;
   - some codimension-$1$ subspace of $X$ is isomorphic to $X$;
   - every closed codimension-$1$ subspace (hyperplane) of $X$ is isomorphic to $X$;
   - there exists a Fredholm operator $A : X \to X$ with $\mathrm{index}(A) = 1$;
   - every integer $n \in \mathbb{Z}$ is realized as $\mathrm{index}(A)$ for some Fredholm
     operator $A : X \to X$.
   We also prove that $\ell^\infty(\mathbb{N}, \mathbb{R})$ is infinite-dimensional
   (`ContinuousLinearMap.not_finiteDimensional_lp_top_real`) and satisfies all five TFAE
   conditions (`ContinuousLinearMap.nonempty_lp_top_equiv_prod_real`,
   `ContinuousLinearMap.lp_top_real_satisfies_hyperplane_fredholm_tfae`).

## Main declarations

* `ContinuousLinearMap.IsFredholm.surjective_inclusionInDoubleDual_iff`: Fredholm operators
  preserve and reflect reflexivity of Banach spaces.
* `ContinuousLinearMap.IsFredholm.separableSpace_iff`: Fredholm operators preserve and reflect
  separability of Banach spaces.
* `ContinuousLinearMap.tfae_hyperplane_isomorphic_and_fredholm_index`: five-way equivalence
  linking hyperplane isomorphisms and surjectivity of the Fredholm index on infinite-dimensional
  real Banach spaces.
* `ContinuousLinearMap.nonempty_lp_top_equiv_prod_real`: tail-and-head splitting isomorphism
  `ℓ^∞(ℕ, ℝ) ≃L[ℝ] ℓ^∞(ℕ, ℝ) × ℝ`.
* `ContinuousLinearMap.not_finiteDimensional_lp_top_real`: `ℓ^∞(ℕ, ℝ)` is infinite-dimensional.
* `ContinuousLinearMap.lp_top_real_satisfies_hyperplane_fredholm_tfae`: explicit instantiation of
  all five TFAE conditions on `ℓ^∞(ℕ, ℝ)`.
-/

public section

namespace ContinuousLinearMap

open TopologicalSpace

/-! ### Reflexivity and separability invariance under Fredholm operators -/

section ReflexiveSeparable

private lemma fredholm_common_summand
    {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hT : T.IsFredholm) :
    ∃ (M : Submodule 𝕜 X) (_ : IsClosed (M : Set X))
      (N : Submodule 𝕜 X) (_ : FiniteDimensional 𝕜 N)
      (K : Submodule 𝕜 Y) (_ : FiniteDimensional 𝕜 K),
      Nonempty ((M × N) ≃L[𝕜] X) ∧ Nonempty ((M × K) ≃L[𝕜] Y) := by
  have hker : FiniteDimensional 𝕜 (LinearMap.ker T.toLinearMap) := hT.finite_ker
  have hcoker : FiniteDimensional 𝕜 (Y ⧸ LinearMap.range T.toLinearMap) := hT.finite_coker
  set N : Submodule 𝕜 X := LinearMap.ker T.toLinearMap
  set R : Submodule 𝕜 Y := LinearMap.range T.toLinearMap
  let bN := Module.finBasis 𝕜 N
  have hcoord : ∀ i, ∃ g : X →L[𝕜] 𝕜, ∀ x : N, g x = bN.coord i x := by
    intro i
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq N (bN.coord i).toContinuousLinearMap
    exact ⟨g, hg⟩
  choose gN hgN using hcoord
  let P : X →L[𝕜] N := ∑ i, (gN i).smulRight (bN i)
  have hP : ∀ x : N, P x = x := by
    intro x
    simp only [P, sum_apply, ContinuousLinearMap.smulRight_apply, hgN]
    exact bN.sum_repr x
  set M : Submodule 𝕜 X := LinearMap.ker P.toLinearMap
  have hM_closed : IsClosed (M : Set X) := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hprojM : ∀ x : X, x - (P x : X) ∈ M := by
    intro x
    change P (x - (P x : X)) = 0
    rw [map_sub, hP, sub_self]
  let toX : (M × N) →L[𝕜] X :=
    M.subtypeL.comp (ContinuousLinearMap.fst 𝕜 M N) +
      N.subtypeL.comp (ContinuousLinearMap.snd 𝕜 M N)
  let fromX : X →L[𝕜] M × N :=
    ((ContinuousLinearMap.id 𝕜 X - N.subtypeL.comp P).codRestrict M hprojM).prod P
  have hleftX : Function.LeftInverse fromX toX := by
    rintro ⟨m, n⟩
    have hm : P (m : X) = 0 := m.2
    have hn : P (n : X) = n := hP n
    ext
    · change ((m : X) + (n : X)) - (P ((m : X) + (n : X)) : X) = m
      rw [map_add, hm, zero_add, hn, add_sub_cancel_right]
    · change (P ((m : X) + (n : X)) : X) = (n : X)
      rw [map_add, hm, zero_add, hn]
  have hrightX : Function.RightInverse fromX toX := by
    intro x
    change (x - (P x : X)) + (P x : X) = x
    exact sub_add_cancel x (P x : X)
  let eX : (M × N) ≃L[𝕜] X :=
    ContinuousLinearEquiv.equivOfInverse toX fromX hleftX hrightX
  obtain ⟨K, hRK⟩ := Submodule.exists_isCompl R
  have hK_fin : FiniteDimensional 𝕜 K :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl R K hRK)
  have : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  let Φ : (M × K) →L[𝕜] Y :=
    T.comp (M.subtypeL.comp (ContinuousLinearMap.fst 𝕜 M K)) +
      K.subtypeL.comp (ContinuousLinearMap.snd 𝕜 M K)
  have hΦ_bij : Function.Bijective Φ.toLinearMap := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨m, k⟩ hmk
      change T (m : X) + (k : Y) = 0 at hmk
      have hTm : T (m : X) ∈ R ⊓ K := by
        refine ⟨LinearMap.mem_range_self T.toLinearMap (m : X), ?_⟩
        have hk : (-(k : Y)) ∈ K := K.neg_mem k.2
        rwa [add_eq_zero_iff_eq_neg.mp hmk]
      rw [hRK.disjoint.eq_bot, Submodule.mem_bot] at hTm
      have hk0 : (k : Y) = 0 := by simpa [hTm] using hmk
      have hmN : (m : X) ∈ N := hTm
      have hm0 : (m : X) = 0 := by
        have h1 : P (m : X) = ⟨(m : X), hmN⟩ := hP ⟨(m : X), hmN⟩
        have h2 : P (m : X) = 0 := m.2
        exact congrArg Subtype.val (h1.symm.trans h2)
      ext
      · exact hm0
      · exact hk0
    · intro y
      have hy : y ∈ R ⊔ K := by rw [hRK.sup_eq_top]; trivial
      obtain ⟨r, hr, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨x, rfl⟩ := hr
      have hTPx : T (P x : X) = 0 := (P x).2
      have hTproj : T (x - (P x : X)) = T x := by
        rw [map_sub, hTPx, sub_zero]
      exact ⟨(⟨x - (P x : X), hprojM x⟩, ⟨k, hk⟩), by
        change T (x - (P x : X)) + k = T x + k
        rw [hTproj]⟩
  let eY : (M × K) ≃L[𝕜] Y :=
    (LinearEquiv.ofBijective Φ.toLinearMap hΦ_bij).toContinuousLinearEquivOfContinuous Φ.continuous
  exact ⟨M, hM_closed, N, hker, K, hK_fin, ⟨eX⟩, ⟨eY⟩⟩

private lemma surjective_inclusionInDoubleDual_iff_of_prod_finDim
    {𝕜 : Type*} [RCLike 𝕜]
    {M N X : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    [NormedAddCommGroup N] [NormedSpace 𝕜 N] [FiniteDimensional 𝕜 N]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : (M × N) ≃L[𝕜] X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 M) := by
  let ιM : M →L[𝕜] X := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl 𝕜 M N)
  let πM : X →L[𝕜] M := (ContinuousLinearMap.fst 𝕜 M N).comp e.symm.toContinuousLinearMap
  let ιN : N →L[𝕜] X := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 M N)
  let πN : X →L[𝕜] N := (ContinuousLinearMap.snd 𝕜 M N).comp e.symm.toContinuousLinearMap
  have hπM : ∀ m : M, πM (ιM m) = m := fun m ↦ by
    change (e.symm (e (m, 0))).1 = m
    rw [e.symm_apply_apply]
  have hdecomp : ∀ x : X, ιM (πM x) + ιN (πN x) = x := fun x ↦ by
    change e (πM x, 0) + e (0, πN x) = x
    rw [← map_add]
    have hp : (πM x, (0 : N)) + ((0 : M), πN x) = e.symm x := by
      ext <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_add_mk, add_zero,
        zero_add, Prod.mk.eta, πM, πN]
    rw [hp, e.apply_symm_apply]
  let bN := Module.finBasis 𝕜 N
  constructor
  · intro hX φ
    obtain ⟨x, hx⟩ := hX (φ.comp (ιM.precomp 𝕜))
    refine ⟨πM x, ContinuousLinearMap.ext fun f ↦ ?_⟩
    have hcomp : (f.comp πM).comp ιM = f := by
      ext m
      exact congrArg f (hπM m)
    simpa [hcomp] using congrFun (congrArg DFunLike.coe hx) (f.comp πM)
  · intro hM Ψ
    obtain ⟨m, hm⟩ := hM (Ψ.comp (πM.precomp 𝕜))
    let c : Fin (Module.finrank 𝕜 N) → (N →L[𝕜] 𝕜) := fun i ↦ (bN.coord i).toContinuousLinearMap
    let n : N := ∑ i, Ψ ((c i).comp πN) • bN i
    refine ⟨ιM m + ιN n, ContinuousLinearMap.ext fun g ↦ ?_⟩
    have hm_val : g (ιM m) = Ψ ((g.comp ιM).comp πM) := by
      simpa using congrFun (congrArg DFunLike.coe hm) (g.comp ιM)
    have hn_coord : ∀ f : N →L[𝕜] 𝕜, f = ∑ i, f (bN i) • c i := by
      intro f
      ext v
      simp only [sum_apply, smul_apply, c]
      conv_lhs => rw [← bN.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      simp only [smul_eq_mul, LinearMap.coe_toContinuousLinearMap', bN.coord_apply, mul_comm]
    have hsum_comp : (g.comp ιN).comp πN = ∑ i, g (ιN (bN i)) • ((c i).comp πN) := by
      ext x
      have h1 := congrFun (congrArg DFunLike.coe (hn_coord (g.comp ιN))) (πN x)
      simpa [sum_apply, smul_apply] using h1
    have hn_val : g (ιN n) = Ψ ((g.comp ιN).comp πN) := by
      change (g.comp ιN) (∑ i, Ψ ((c i).comp πN) • bN i) = Ψ ((g.comp ιN).comp πN)
      rw [map_sum, hsum_comp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    have hg_decomp : (g.comp ιM).comp πM + (g.comp ιN).comp πN = g := by
      ext x
      change g (ιM (πM x)) + g (ιN (πN x)) = g x
      rw [← map_add, hdecomp]
    change g (ιM m + ιN n) = Ψ g
    rw [map_add, hm_val, hn_val, ← map_add, hg_decomp]

private lemma separableSpace_iff_of_prod_finDim
    {𝕜 : Type*} [RCLike 𝕜]
    {M N X : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    [NormedAddCommGroup N] [NormedSpace 𝕜 N] [FiniteDimensional 𝕜 N]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : (M × N) ≃L[𝕜] X) :
    SeparableSpace X ↔ SeparableSpace M := by
  let ιM : M →L[𝕜] X := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl 𝕜 M N)
  let πM : X →L[𝕜] M := (ContinuousLinearMap.fst 𝕜 M N).comp e.symm.toContinuousLinearMap
  have hπM : ∀ m : M, πM (ιM m) = m := fun m ↦ by
    change (e.symm (e (m, 0))).1 = m
    rw [e.symm_apply_apply]
  constructor
  · intro hX
    obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
    refine ⟨πM '' s, hsc.image πM, fun m ↦ ?_⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨z, hzU, hzs⟩ := mem_closure_iff_nhds.mp (hsd (ιM m)) (πM ⁻¹' U)
      (πM.continuous.continuousAt.preimage_mem_nhds (by simpa [hπM m] using hU))
    exact ⟨πM z, hzU, z, hzs, rfl⟩
  · intro hM
    have : ProperSpace N := FiniteDimensional.proper_rclike 𝕜 N
    have : SeparableSpace N := inferInstance
    have : SeparableSpace (M × N) := inferInstance
    obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (M × N)
    refine ⟨e '' s, hsc.image e, fun x ↦ ?_⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨z, hzU, hzs⟩ := mem_closure_iff_nhds.mp (hsd (e.symm x)) (e ⁻¹' U)
      (e.continuous.continuousAt.preimage_mem_nhds (by simpa using hU))
    exact ⟨e z, hzU, z, hzs, rfl⟩

/-- **Reflexivity invariance under Fredholm operators.** If `T : X →L[𝕜] Y` is a Fredholm operator
between Banach spaces over `𝕜` (`ℝ` or `ℂ`), then `X` is reflexive if and only if `Y` is
reflexive. -/
theorem IsFredholm.surjective_inclusionInDoubleDual_iff
    {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hT : T.IsFredholm) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y) := by
  obtain ⟨M, _, N, hN, K, hK, ⟨eX⟩, ⟨eY⟩⟩ := fredholm_common_summand hT
  exact (surjective_inclusionInDoubleDual_iff_of_prod_finDim eX).trans
    (surjective_inclusionInDoubleDual_iff_of_prod_finDim eY).symm

/-- **Separability invariance under Fredholm operators.** If `T : X →L[𝕜] Y` is a Fredholm operator
between Banach spaces over `𝕜` (`ℝ` or `ℂ`), then `X` is separable if and only if `Y` is
separable. -/
theorem IsFredholm.separableSpace_iff
    {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hT : T.IsFredholm) :
    SeparableSpace X ↔ SeparableSpace Y := by
  obtain ⟨M, _, N, hN, K, hK, ⟨eX⟩, ⟨eY⟩⟩ := fredholm_common_summand hT
  exact (separableSpace_iff_of_prod_finDim eX).trans
    (separableSpace_iff_of_prod_finDim eY).symm

end ReflexiveSeparable

/-! ### Hyperplane isomorphisms and surjectivity of the Fredholm index -/

section HyperplaneTFAE

private lemma nonempty_equiv_of_bijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) (hf : Function.Bijective f) : Nonempty (E ≃L[ℝ] F) :=
  ⟨(LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquivOfContinuous f.continuous⟩

private lemma cancel_prod_real_aux
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : (Y × ℝ) ≃L[ℝ] (Z × ℝ)) (hc : (S (0, 1)).2 ≠ 0) : Nonempty (Y ≃L[ℝ] Z) := by
  let c : ℝ := (S (0, 1)).2
  let h : Y →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Z ℝ).comp
      (S.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Y ℝ))
  let α : Y →L[ℝ] ℝ := (-c⁻¹) • h
  let F : Y →L[ℝ] Z :=
    (ContinuousLinearMap.fst ℝ Z ℝ).comp
      (S.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ Y).prod α))
  let G : Z →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y ℝ).comp
      (S.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Z ℝ))
  have hS_snd : ∀ (y : Y) (t : ℝ), (S (y, t)).2 = h y + t * c := by
    intro y t
    have hdecomp : (y, t) = (y, (0 : ℝ)) + t • ((0 : Y), (1 : ℝ)) := by
      ext <;> simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero,
        zero_add]
    rw [hdecomp, map_add, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_snd', h, c]
  have hS_alpha : ∀ y : Y, S (y, α y) = (F y, 0) := by
    intro y
    apply Prod.ext
    · rfl
    · rw [hS_snd]
      simp only [α, smul_apply, smul_eq_mul]
      field_simp [c, hc]
      ring
  have hleft : Function.LeftInverse G F := by
    intro y
    have hy : S.symm (F y, 0) = (y, α y) := by rw [← hS_alpha y, S.symm_apply_apply]
    exact congrArg Prod.fst hy
  have hright : Function.RightInverse G F := by
    intro z
    let p := S.symm (z, 0)
    have hp : S p = (z, 0) := S.apply_symm_apply (z, 0)
    have hp2 : p.2 = α p.1 := by
      have h0 : (S (p.1, p.2)).2 = 0 := by rw [Prod.mk.eta, hp]
      rw [hS_snd] at h0
      simp only [α, smul_apply, smul_eq_mul]
      have hc' : c ≠ 0 := hc
      field_simp [c, hc']
      linarith
    have hFp : (F p.1, (0 : ℝ)) = (z, 0) := by rw [← hS_alpha p.1, ← hp2, Prod.mk.eta, hp]
    exact congrArg Prod.fst hFp
  exact ⟨⟨⟨F.toLinearMap, G.toLinearMap, hleft, hright⟩, F.continuous, G.continuous⟩⟩

private lemma cancel_prod_real
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : (Y × ℝ) ≃L[ℝ] (Z × ℝ)) : Nonempty (Y ≃L[ℝ] Z) := by
  by_cases hc : (T (0, 1)).2 = 0
  · let p := T.symm (0, 1)
    have hp : T p = (0, 1) := T.apply_symm_apply (0, 1)
    have hy0 : (T (p.1, 0)).2 = 1 := by
      have hdecomp : p = (p.1, (0 : ℝ)) + p.2 • ((0 : Y), (1 : ℝ)) := by
        ext <;> simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk,
          add_zero, zero_add, Prod.mk.eta]
      have h2 := congrArg Prod.snd hp
      rw [hdecomp, map_add, map_smul] at h2
      simp only [Prod.snd_add, Prod.smul_snd, hc, smul_eq_mul, mul_zero, add_zero] at h2
      exact h2
    let u1 : (Y × ℝ) →L[ℝ] (Y × ℝ) :=
      (ContinuousLinearMap.fst ℝ Y ℝ + (ContinuousLinearMap.snd ℝ Y ℝ).smulRight p.1).prod
        (ContinuousLinearMap.snd ℝ Y ℝ)
    let u2 : (Y × ℝ) →L[ℝ] (Y × ℝ) :=
      (ContinuousLinearMap.fst ℝ Y ℝ - (ContinuousLinearMap.snd ℝ Y ℝ).smulRight p.1).prod
        (ContinuousLinearMap.snd ℝ Y ℝ)
    have hu_left : Function.LeftInverse u2 u1 := by
      rintro ⟨y, t⟩
      ext <;> simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', sub_apply,
        add_sub_cancel_right, u2, u1]
    have hu_right : Function.RightInverse u2 u1 := by
      rintro ⟨y, t⟩
      ext <;> simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', add_apply,
        sub_add_cancel, u1, u2]
    let U : (Y × ℝ) ≃L[ℝ] (Y × ℝ) :=
      ⟨⟨u1.toLinearMap, u2.toLinearMap, hu_left, hu_right⟩, u1.continuous, u2.continuous⟩
    let S : (Y × ℝ) ≃L[ℝ] (Z × ℝ) := U.trans T
    have hSc : (S (0, 1)).2 ≠ 0 := by
      have hU01 : U (0, 1) = (p.1, 0) + (0, 1) := by
        ext <;> simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_add,
          ContinuousLinearMap.coe_fst, ContinuousLinearMap.coe_smulRight,
          ContinuousLinearMap.coe_snd, ContinuousLinearMap.coe_coe,
          ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.prod_apply,
          LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply, LinearMap.fst_apply,
          LinearMap.coe_smulRight, LinearMap.snd_apply, one_smul, zero_add, Prod.mk_add_mk,
          add_zero, U, u1]
      change (T (U (0, 1))).2 ≠ 0
      rw [hU01, map_add]
      simp only [Prod.snd_add, hy0, hc, add_zero, ne_eq, one_ne_zero, not_false_eq_true]
    exact cancel_prod_real_aux S hSc
  · exact cancel_prod_real_aux T hc

private lemma hyperplane_split
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (M : Subspace ℝ X) (hclosed : IsClosed (M : Set X))
    (hcodim : Module.finrank ℝ (X ⧸ M) = 1) : Nonempty ((M × ℝ) ≃L[ℝ] X) := by
  have : CompleteSpace M := hclosed.completeSpace_coe
  have : Module.Finite ℝ (X ⧸ M) := Module.finite_of_finrank_eq_succ hcodim
  let b : Module.Basis (Fin 1) ℝ (X ⧸ M) := Module.finBasisOfFinrankEq ℝ (X ⧸ M) hcodim
  obtain ⟨x0, hx0⟩ := Submodule.mkQ_surjective M (b 0)
  let f : (M × ℝ) →L[ℝ] X :=
    M.subtypeL.comp (ContinuousLinearMap.fst ℝ M ℝ) +
      (ContinuousLinearMap.snd ℝ M ℝ).smulRight x0
  have hinj : Function.Injective f.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨m, t⟩ hmt
    change m.1 + t • x0 = 0 at hmt
    have hq : M.mkQ (m.1 + t • x0) = 0 := by rw [hmt, map_zero]
    rw [map_add, map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr m.2,
      zero_add, hx0] at hq
    have ht : t = 0 := by simpa using congrArg (fun q ↦ b.repr q 0) hq
    subst ht
    simp only [zero_smul, add_zero] at hmt
    ext
    · exact hmt
    · rfl
  have hsurj : Function.Surjective f := by
    intro x
    let c : ℝ := b.repr (M.mkQ x) 0
    have hrepr : c • b 0 = M.mkQ x := by
      have := b.sum_repr (M.mkQ x)
      simpa [c] using this
    have hmem : x - c • x0 ∈ M := by
      rw [← Submodule.ker_mkQ M, LinearMap.mem_ker, map_sub, map_smul, hx0, hrepr, sub_self]
    refine ⟨(⟨x - c • x0, hmem⟩, c), ?_⟩
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      Submodule.coe_subtypeL, Submodule.subtype_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', sub_add_cancel, f]
  exact nonempty_equiv_of_bijective f ⟨hinj, hsurj⟩

private lemma fin_succ_equiv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    Nonempty ((X × (Fin (k + 1) → ℝ)) ≃L[ℝ] ((X × (Fin k → ℝ)) × ℝ)) := by
  let fwd : (X × (Fin (k + 1) → ℝ)) →L[ℝ] ((X × (Fin k → ℝ)) × ℝ) :=
    ((ContinuousLinearMap.fst ℝ X (Fin (k + 1) → ℝ)).prod
      ((ContinuousLinearMap.pi fun i : Fin k ↦ ContinuousLinearMap.proj i.succ).comp
        (ContinuousLinearMap.snd ℝ X (Fin (k + 1) → ℝ)))).prod
      ((ContinuousLinearMap.proj (0 : Fin (k + 1))).comp
        (ContinuousLinearMap.snd ℝ X (Fin (k + 1) → ℝ)))
  let bwd : ((X × (Fin k → ℝ)) × ℝ) →L[ℝ] (X × (Fin (k + 1) → ℝ)) :=
    ((ContinuousLinearMap.fst ℝ X (Fin k → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (X × (Fin k → ℝ)) ℝ)).prod
      (ContinuousLinearMap.pi fun j : Fin (k + 1) ↦
        Fin.cases
          (ContinuousLinearMap.snd ℝ (X × (Fin k → ℝ)) ℝ)
          (fun i : Fin k ↦
            (ContinuousLinearMap.proj i).comp
              ((ContinuousLinearMap.snd ℝ X (Fin k → ℝ)).comp
                (ContinuousLinearMap.fst ℝ (X × (Fin k → ℝ)) ℝ)))
          j)
  have hleft : Function.LeftInverse bwd fwd := by
    rintro ⟨y, v⟩
    apply Prod.ext
    · rfl
    · ext j
      refine Fin.cases ?_ ?_ j <;> simp only [ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_pi',
        ContinuousLinearMap.proj_apply, Fin.cases_zero, bwd, fwd, Fin.cases_succ, implies_true]
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨⟨y, w⟩, r⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · ext i
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_pi',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, Fin.cases_succ,
          Fin.cases_zero, fwd, bwd]
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, Fin.cases_succ, Fin.cases_zero, fwd, bwd]
  exact ⟨⟨⟨fwd.toLinearMap, bwd.toLinearMap, hleft, hright⟩, fwd.continuous, bwd.continuous⟩⟩

private lemma equiv_fin_prod_of_equiv_prod_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e1 : X ≃L[ℝ] X × ℝ) (k : ℕ) :
    Nonempty (X ≃L[ℝ] (X × (Fin k → ℝ))) := by
  induction k with
  | zero =>
    let f0 : X →L[ℝ] (X × (Fin 0 → ℝ)) := (ContinuousLinearMap.id ℝ X).prod 0
    let g0 : (X × (Fin 0 → ℝ)) →L[ℝ] X := ContinuousLinearMap.fst ℝ X (Fin 0 → ℝ)
    have hl : Function.LeftInverse g0 f0 := fun _ ↦ rfl
    have hr : Function.RightInverse g0 f0 := by
      rintro ⟨x, v⟩
      apply Prod.ext
      · rfl
      · ext i; exact Fin.elim0 i
    exact ⟨⟨⟨f0.toLinearMap, g0.toLinearMap, hl, hr⟩, f0.continuous, g0.continuous⟩⟩
  | succ k ih =>
    obtain ⟨ek'⟩ := ih
    obtain ⟨es⟩ := fin_succ_equiv (X := X) k
    exact ⟨(e1.trans (ek'.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans es.symm⟩

private lemma exists_fredholm_index_nat_of_equiv_prod_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (e1 : X ≃L[ℝ] X × ℝ) (k : ℕ) :
    ∃ A : X →L[ℝ] X, A.IsFredholm ∧ A.index = (k : ℤ) := by
  obtain ⟨ek'⟩ := equiv_fin_prod_of_equiv_prod_real e1 k
  let A : X →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X (Fin k → ℝ)).comp ek'.toContinuousLinearMap
  have hrange : LinearMap.range A.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨ek'.symm (y, 0), ?_⟩
    simp only [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_fst,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearMap.coe_comp,
      LinearMap.coe_fst, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, A]
  have : Subsingleton (X ⧸ LinearMap.range A.toLinearMap) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hrange]
    trivial
  have hcoker_fin : FiniteDimensional ℝ (X ⧸ LinearMap.range A.toLinearMap) := inferInstance
  have hcoker_rank : Module.finrank ℝ (X ⧸ LinearMap.range A.toLinearMap) = 0 :=
    Module.finrank_zero_of_subsingleton
  let eKer : LinearMap.ker A.toLinearMap ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x ↦ (ek' x.1).2
      invFun := fun v ↦ ⟨ek'.symm (0, v), by
        simp only [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_fst,
          ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearMap.mem_ker,
          LinearMap.coe_comp, LinearMap.coe_fst, LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv, Function.comp_apply,
          ContinuousLinearEquiv.apply_symm_apply, A]⟩
      left_inv := fun x ↦ by
        have hx1 : (ek' x.1).1 = 0 := x.2
        ext
        calc
          ek'.symm (0, (ek' x.1).2) = ek'.symm ((ek' x.1).1, (ek' x.1).2) := by rw [hx1]
          _ = ek'.symm (ek' x.1) := by rw [Prod.mk.eta]
          _ = x.1 := ek'.symm_apply_apply x.1
      right_inv := fun v ↦ by simp only [ContinuousLinearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add, Prod.snd_add]
      map_smul' := fun r x ↦ by
        simp only [SetLike.val_smul, map_smul, Prod.smul_snd, RingHom.id_apply] }
  have hker_fin : FiniteDimensional ℝ (LinearMap.ker A.toLinearMap) :=
    Module.Finite.equiv eKer.symm
  have hker_rank : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = k := by
    rw [eKer.finrank_eq, Module.finrank_fin_fun]
  refine ⟨A, IsFredholm.of_finite_ker_coker A hker_fin hcoker_fin, ?_⟩
  rw [index_eq_finrank_sub, hker_rank, hcoker_rank]
  simp only [CharP.cast_eq_zero, sub_zero]

private lemma exists_fredholm_index_neg_nat_of_equiv_prod_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (e1 : X ≃L[ℝ] X × ℝ) (k : ℕ) :
    ∃ A : X →L[ℝ] X, A.IsFredholm ∧ A.index = -(k : ℤ) := by
  obtain ⟨ek'⟩ := equiv_fin_prod_of_equiv_prod_real e1 k
  let A : X →L[ℝ] X :=
    ek'.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X (Fin k → ℝ))
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : ek'.symm (x, 0) = 0 := hx
    have h0 : (x, (0 : Fin k → ℝ)) = 0 := by
      rw [← ek'.apply_symm_apply (x, 0), hx', map_zero]
    exact congrArg Prod.fst h0
  have : Subsingleton (LinearMap.ker A.toLinearMap) := by rw [hker]; infer_instance
  have hker_fin : FiniteDimensional ℝ (LinearMap.ker A.toLinearMap) := inferInstance
  have hker_rank : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = 0 :=
    Module.finrank_zero_of_subsingleton
  let φ : X →ₗ[ℝ] (Fin k → ℝ) :=
    (ContinuousLinearMap.snd ℝ X (Fin k → ℝ)).toLinearMap.comp ek'.toLinearEquiv.toLinearMap
  have hrange_eq : LinearMap.range A.toLinearMap = LinearMap.ker φ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp only [ContinuousLinearMap.coe_snd, ContinuousLinearMap.toLinearMap_comp,
        ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
        ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearMap.coe_inl,
        LinearMap.coe_comp, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
        LinearMap.coe_inl, Function.comp_apply, LinearMap.mem_ker, LinearMap.coe_snd,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply, φ, A]
    · intro hx
      have hx2 : (ek' x).2 = 0 := hx
      refine ⟨(ek' x).1, ?_⟩
      change ek'.symm ((ek' x).1, 0) = x
      rw [← hx2, Prod.mk.eta, ek'.symm_apply_apply]
  have hφ_surj : Function.Surjective φ := by
    intro v
    refine ⟨ek'.symm (0, v), ?_⟩
    simp only [ContinuousLinearMap.coe_snd, LinearMap.coe_comp, LinearMap.coe_snd,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, φ]
  let eCoker : (X ⧸ LinearMap.range A.toLinearMap) ≃ₗ[ℝ] (Fin k → ℝ) :=
    (Submodule.quotEquivOfEq _ _ hrange_eq).trans (φ.quotKerEquivOfSurjective hφ_surj)
  have hcoker_fin : FiniteDimensional ℝ (X ⧸ LinearMap.range A.toLinearMap) :=
    Module.Finite.equiv eCoker.symm
  have hcoker_rank : Module.finrank ℝ (X ⧸ LinearMap.range A.toLinearMap) = k := by
    rw [eCoker.finrank_eq, Module.finrank_fin_fun]
  refine ⟨A, IsFredholm.of_finite_ker_coker A hker_fin hcoker_fin, ?_⟩
  rw [index_eq_finrank_sub, hker_rank, hcoker_rank]
  simp only [CharP.cast_eq_zero, zero_sub]

private lemma equiv_prod_real_of_exists_fredholm_index_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A : X →L[ℝ] X} (hA_fred : A.IsFredholm) (hind : A.index = 1) :
    Nonempty (X ≃L[ℝ] X × ℝ) := by
  let K : Subspace ℝ X := LinearMap.ker A.toLinearMap
  let R : Subspace ℝ X := LinearMap.range A.toLinearMap
  have : FiniteDimensional ℝ K := hA_fred.finite_ker
  have : FiniteDimensional ℝ (X ⧸ R) := hA_fred.finite_coker
  let m : ℕ := Module.finrank ℝ (X ⧸ R)
  have hK_dim : Module.finrank ℝ K = m + 1 := by
    rw [index_eq_finrank_sub] at hind
    change (Module.finrank ℝ K : ℤ) - (m : ℤ) = 1 at hind
    omega
  let bC : Module.Basis (Fin m) ℝ (X ⧸ R) := Module.finBasis ℝ (X ⧸ R)
  choose c_vec hc_vec using fun i : Fin m ↦ Submodule.mkQ_surjective R (bC i)
  let g : (Fin m → ℝ) →L[ℝ] X :=
    ∑ i : Fin m, (ContinuousLinearMap.proj i).smulRight (c_vec i)
  have hmkQ_g : ∀ v : Fin m → ℝ, R.mkQ (g v) = ∑ i : Fin m, v i • bC i := by
    intro v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      map_sum, map_smul, hc_vec, g]
  let bK : Module.Basis (Fin (m + 1)) ℝ K := Module.finBasisOfFinrankEq ℝ K hK_dim
  choose F hF using fun i : Fin (m + 1) ↦
    exists_extension_norm_eq K (bK.coord i).toContinuousLinearMap
  let P : X →L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearMap.pi F
  have hP_on_K : ∀ k : K, P k.1 = bK.equivFun k := fun k ↦ by ext i; exact (hF i).1 k
  let Φ : (X × (Fin m → ℝ)) →L[ℝ] (X × (Fin (m + 1) → ℝ)) :=
    (A.comp (ContinuousLinearMap.fst ℝ X (Fin m → ℝ)) +
      g.comp (ContinuousLinearMap.snd ℝ X (Fin m → ℝ))).prod
      (P.comp (ContinuousLinearMap.fst ℝ X (Fin m → ℝ)))
  have hinj : Function.Injective Φ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, v⟩ hxv
    have h1 : A x + g v = 0 := congrArg Prod.fst hxv
    have h2 : P x = 0 := congrArg Prod.snd hxv
    have hq : R.mkQ (A x + g v) = 0 := by rw [h1, map_zero]
    have hqA : R.mkQ (A x) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).mpr (LinearMap.mem_range_self A.toLinearMap x)
    rw [map_add, hqA, zero_add, hmkQ_g] at hq
    have hv : v = 0 := by
      ext i
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent v hq i
    subst hv
    simp only [map_zero, add_zero] at h1
    let k : K := ⟨x, h1⟩
    have hk : bK.equivFun k = 0 := by rw [← hP_on_K k]; exact h2
    have hx : x = 0 := congrArg Subtype.val (bK.equivFun.injective (by simpa using hk))
    subst hx
    rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨y, w⟩
    let v : Fin m → ℝ := bC.equivFun (R.mkQ y)
    have hmem : y - g v ∈ R := by
      rw [← Submodule.ker_mkQ R, LinearMap.mem_ker, map_sub, hmkQ_g,
        bC.sum_equivFun (R.mkQ y), sub_self]
    obtain ⟨x0, hx0⟩ := hmem
    let k : K := bK.equivFun.symm (w - P x0)
    refine ⟨(x0 + k.1, v), ?_⟩
    apply Prod.ext
    · change A (x0 + k.1) + g v = y
      have hk0 : A k.1 = 0 := k.2
      rw [map_add, hk0, add_zero]
      change A.toLinearMap x0 + g v = y
      rw [hx0, sub_add_cancel]
    · ext i
      change P (x0 + k.1) i = w i
      rw [map_add]
      have hPk : P k.1 = w - P x0 := by
        rw [hP_on_K k]
        exact bK.equivFun.apply_symm_apply (w - P x0)
      change P x0 i + P k.1 i = w i
      rw [hPk]
      simp only [Pi.sub_apply, add_sub_cancel]
  obtain ⟨eΦ⟩ := nonempty_equiv_of_bijective Φ ⟨hinj, hsurj⟩
  have cancel_fin : ∀ k : ℕ,
      Nonempty ((X × (Fin k → ℝ)) ≃L[ℝ] (X × (Fin (k + 1) → ℝ))) →
      Nonempty ((X × (Fin 0 → ℝ)) ≃L[ℝ] (X × (Fin 1 → ℝ))) := by
    intro k hk
    induction k with
    | zero => exact hk
    | succ k ih =>
      obtain ⟨ek1⟩ := hk
      obtain ⟨es1⟩ := fin_succ_equiv (X := X) k
      obtain ⟨es2⟩ := fin_succ_equiv (X := X) (k + 1)
      exact ih (cancel_prod_real ((es1.symm.trans ek1).trans es2))
  obtain ⟨e01⟩ := cancel_fin m ⟨eΦ⟩
  obtain ⟨es0⟩ := fin_succ_equiv (X := X) 0
  let f0 : X →L[ℝ] (X × (Fin 0 → ℝ)) := (ContinuousLinearMap.id ℝ X).prod 0
  let g0 : (X × (Fin 0 → ℝ)) →L[ℝ] X := ContinuousLinearMap.fst ℝ X (Fin 0 → ℝ)
  have hl0 : Function.LeftInverse g0 f0 := fun _ ↦ rfl
  have hr0 : Function.RightInverse g0 f0 := by
    rintro ⟨x, v⟩
    apply Prod.ext
    · rfl
    · ext i; exact Fin.elim0 i
  let e0 : X ≃L[ℝ] (X × (Fin 0 → ℝ)) :=
    ⟨⟨f0.toLinearMap, g0.toLinearMap, hl0, hr0⟩, f0.continuous, g0.continuous⟩
  exact ⟨((e0.trans e01).trans es0).trans (e0.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))⟩

/-- **Hyperplane isomorphism and Fredholm index TFAE.** On any infinite-dimensional real Banach
space `X`, isomorphism with `X × ℝ`, isomorphism with some codimension-`1` subspace, isomorphism
with every closed hyperplane, existence of a Fredholm endomorphism of index `1`, and surjectivity
of the Fredholm index onto `ℤ` are all equivalent. -/
theorem tfae_hyperplane_isomorphic_and_fredholm_index
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : ¬ FiniteDimensional ℝ X) :
    [ Nonempty (X ≃L[ℝ] X × ℝ),
      ∃ M : Subspace ℝ X, Module.finrank ℝ (X ⧸ M) = 1 ∧ Nonempty (M ≃L[ℝ] X),
      ∀ M : Subspace ℝ X, IsClosed (M : Set X) → Module.finrank ℝ (X ⧸ M) = 1 →
        Nonempty (M ≃L[ℝ] X),
      ∃ A : X →L[ℝ] X, A.IsFredholm ∧ A.index = 1,
      ∀ n : ℤ, ∃ A : X →L[ℝ] X, A.IsFredholm ∧ A.index = n
    ].TFAE := by
  tfae_have 1 → 3 := by
    rintro ⟨eX⟩ M hclosed hcodim
    obtain ⟨eM⟩ := hyperplane_split M hclosed hcodim
    exact cancel_prod_real (eM.trans eX)
  tfae_have 3 → 2 := by
    intro h3
    have hex : ∃ x : X, x ≠ 0 := by
      by_contra! hzero
      have : Subsingleton X := ⟨fun x y ↦ by rw [hzero x, hzero y]⟩
      exact hX inferInstance
    obtain ⟨x, hx⟩ := hex
    obtain ⟨g, -, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    let M : Subspace ℝ X := LinearMap.ker g.toLinearMap
    have hclosed : IsClosed (M : Set X) := g.isClosed_ker
    have hsurj : Function.Surjective g.toLinearMap := by
      intro r
      refine ⟨(r / ‖x‖) • x, ?_⟩
      have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp only [map_smul, ContinuousLinearMap.coe_coe, hgx, RCLike.ofReal_real_eq_id, id_eq,
        smul_eq_mul, div_mul_cancel₀ r hnorm]
    have hcodim : Module.finrank ℝ (X ⧸ M) = 1 := by
      rw [(g.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
    exact ⟨M, hcodim, h3 M hclosed hcodim⟩
  tfae_have 2 → 1 := by
    rintro ⟨M, hcodim, ⟨eM⟩⟩
    let u : M ≃ᵤ X :=
      ⟨eM.toEquiv, eM.toContinuousLinearMap.uniformContinuous,
        eM.symm.toContinuousLinearMap.uniformContinuous⟩
    have : CompleteSpace M := u.completeSpace_iff.mpr inferInstance
    have hclosed : IsClosed (M : Set X) :=
      (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
    obtain ⟨eSplit⟩ := hyperplane_split M hclosed hcodim
    have eProd : (M × ℝ) ≃L[ℝ] (X × ℝ) := eM.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    exact ⟨eSplit.symm.trans eProd⟩
  tfae_have 1 → 5 := by
    rintro ⟨e1⟩ n
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact exists_fredholm_index_nat_of_equiv_prod_real e1 k
    · exact exists_fredholm_index_neg_nat_of_equiv_prod_real e1 k
  tfae_have 5 → 4 := fun h ↦ h 1
  tfae_have 4 → 1 := by
    rintro ⟨A, hA_fred, hind⟩
    exact equiv_prod_real_of_exists_fredholm_index_one hA_fred hind
  tfae_finish

/-- Positive witness: `ℓ^∞(ℕ, ℝ)` is linearly homeomorphic to `ℓ^∞(ℕ, ℝ) × ℝ` via the tail/head
splitting `f ↦ (fun n ↦ f (n + 1), f 0)`, so every condition in
`tfae_hyperplane_isomorphic_and_fredholm_index` holds for `ℓ^∞(ℕ, ℝ)`. -/
theorem nonempty_lp_top_equiv_prod_real :
    Nonempty ((lp (fun _ : ℕ ↦ ℝ) ⊤) ≃L[ℝ] (lp (fun _ : ℕ ↦ ℝ) ⊤) × ℝ) := by
  have : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
  have htop : (⊤ : ENNReal) ≠ 0 := ENNReal.top_ne_zero
  let tailFun (x : lp (fun _ : ℕ ↦ ℝ) ⊤) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ⟨fun n ↦ x (n + 1), memℓp_infty ⟨‖x‖, by
      rintro _ ⟨n, rfl⟩
      exact lp.norm_apply_le_norm htop x (n + 1)⟩⟩
  let tailCLM : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    LinearMap.mkContinuous
      { toFun := tailFun
        map_add' := fun x y ↦ by ext n; rfl
        map_smul' := fun c x ↦ by ext n; rfl } 1
      (fun x ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
          lp.norm_apply_le_norm htop x (n + 1))
  let headCLM : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ x 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1
      (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm htop x 0)
  let fwd : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] (lp (fun _ : ℕ ↦ ℝ) ⊤) × ℝ := tailCLM.prod headCLM
  let consFun (p : (lp (fun _ : ℕ ↦ ℝ) ⊤) × ℝ) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ⟨fun n ↦ match n with | 0 => p.2 | k + 1 => p.1 k, memℓp_infty ⟨‖p‖, by
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact le_max_right ‖p.1‖ ‖p.2‖
      | succ k => exact (lp.norm_apply_le_norm htop p.1 k).trans (le_max_left ‖p.1‖ ‖p.2‖)⟩⟩
  let bwd : ((lp (fun _ : ℕ ↦ ℝ) ⊤) × ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    LinearMap.mkContinuous
      { toFun := consFun
        map_add' := fun p q ↦ by ext n; cases n <;> rfl
        map_smul' := fun c p ↦ by ext n; cases n <;> rfl } 1
      (fun p ↦ by
        rw [one_mul]
        refine lp.norm_le_of_forall_le (norm_nonneg p) fun n ↦ ?_
        cases n with
        | zero => exact le_max_right ‖p.1‖ ‖p.2‖
        | succ k => exact (lp.norm_apply_le_norm htop p.1 k).trans (le_max_left ‖p.1‖ ‖p.2‖))
  have hl : Function.LeftInverse bwd fwd := fun x ↦ by ext n; cases n <;> rfl
  have hr : Function.RightInverse bwd fwd := fun p ↦ by
    apply Prod.ext
    · ext n; rfl
    · rfl
  exact ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd hl hr⟩

/-- `ℓ^∞(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_top_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro hfin
  have hlin : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hval : (∑ j ∈ s, g j • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ j (1 : ℝ)) i = 0 := by
      rw [hsum]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply] at hval
    have heq : ∑ j ∈ s, (g j • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ j (1 : ℝ)) i = g i := by
      rw [Finset.sum_eq_single i]
      · simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one]
      · intro j _ hji
        simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne ⊤ j 1 hji.symm, smul_zero]
      · intro hi'; exact (hi' hi).elim
    rwa [heq] at hval
  exact Module.Finite.not_linearIndependent_of_infinite _ hlin

/-- All five equivalent conditions in `tfae_hyperplane_isomorphic_and_fredholm_index` hold for the
infinite-dimensional Banach space `ℓ^∞(ℕ, ℝ)`. -/
theorem lp_top_real_satisfies_hyperplane_fredholm_tfae :
    Nonempty ((lp (fun _ : ℕ ↦ ℝ) ⊤) ≃L[ℝ] (lp (fun _ : ℕ ↦ ℝ) ⊤) × ℝ) ∧
      (∃ M : Subspace ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤),
        Module.finrank ℝ ((lp (fun _ : ℕ ↦ ℝ) ⊤) ⧸ M) = 1 ∧
          Nonempty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)) ∧
      (∀ M : Subspace ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤), IsClosed (M : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) →
        Module.finrank ℝ ((lp (fun _ : ℕ ↦ ℝ) ⊤) ⧸ M) = 1 →
          Nonempty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)) ∧
      (∃ A : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤, A.IsFredholm ∧ A.index = 1) ∧
      (∀ n : ℤ,
        ∃ A : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤, A.IsFredholm ∧ A.index = n) := by
  have htfae := tfae_hyperplane_isomorphic_and_fredholm_index not_finiteDimensional_lp_top_real
  have h1 := nonempty_lp_top_equiv_prod_real
  exact ⟨h1, (htfae.out 1 2).mp h1, (htfae.out 1 3).mp h1,
    (htfae.out 1 4).mp h1, (htfae.out 1 5).mp h1⟩

end HyperplaneTFAE

end ContinuousLinearMap

end
