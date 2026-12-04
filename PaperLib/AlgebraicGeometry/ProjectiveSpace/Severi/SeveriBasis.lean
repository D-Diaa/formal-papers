module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.Terracini
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.Veronese

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Severi Classification Foundations: Universal Apex Exclusion and Tangential Projections

Foundational lemmas for Severi's classification of smooth nondegenerate $2$-secant defective
surfaces $X \subseteq \mathbb{P}^5_K$ in characteristic zero.

## Main definitions

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.IsClosedSeveriSurface`: closure-normalized Severi
  surface hypotheses in $\mathbb{P}^5_K$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.linearPullbackAlgHom`: polynomial pullback along a
  linear map $K^6 \to K^3$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.isClosedSeveriSurface_projZariskiClosure`,
  `isClosedSeveriSurface_image_map_linearEquiv`, `exists_coord_normalization_at_point`: passage to
  projective Zariski closure, linear equivariance, and smooth coordinate normalization.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.not_forall_mem_affineTangentSpace_of_ne_zero`:
  Universal Apex Exclusion on nonempty Zariski-open cone subsets.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_pair_cone_finrank_sup_eq_five`: generic
  $5$-dimensional tangent sum with mutual non-tangency.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_tangential_projection_poly`: tangential
  projection along $\widehat{T}_p X$ lands in an irreducible homogeneous plane curve of degree
  $d \ge 2$.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open Function MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section ClosedSeveriSurface

/-- Closure-normalized hypotheses for a smooth nondegenerate irreducible $2$-secant defective
surface $X \subseteq \mathbb{P}^5_K$: Zariski-closed, nonempty, prime affine-cone vanishing ideal,
nondegenerate, affine cone dimension $3$, tangent dimension $3$ at every point, and pairwise
tangent sum dimension at most $5$. -/
@[expose]
def IsClosedSeveriSurface (K : Type*) [Field K] (X : Set (ℙ K (Fin 6 → K))) : Prop :=
  Projectivization.projZariskiClosure X = X ∧
    X.Nonempty ∧
    (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)).IsPrime ∧
    Projectivization.IsNondegenerate X ∧
    Projectivization.affineConeDim K X = 3 ∧
    (∀ x ∈ X, Module.finrank K ↥(Projectivization.affineTangentSpace X x) = 3) ∧
    (∀ x ∈ X, ∀ y ∈ X,
      Module.finrank K ↥(Projectivization.affineTangentSpace X x ⊔
        Projectivization.affineTangentSpace X y) ≤ 5)

/-- Definitional unfolding of `IsClosedSeveriSurface`. -/
theorem isClosedSeveriSurface_def (K : Type*) [Field K] (X : Set (ℙ K (Fin 6 → K))) :
    IsClosedSeveriSurface K X ↔
      Projectivization.projZariskiClosure X = X ∧
        X.Nonempty ∧
        (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)).IsPrime ∧
        Projectivization.IsNondegenerate X ∧
        Projectivization.affineConeDim K X = 3 ∧
        (∀ x ∈ X, Module.finrank K ↥(Projectivization.affineTangentSpace X x) = 3) ∧
        (∀ x ∈ X, ∀ y ∈ X,
          Module.finrank K ↥(Projectivization.affineTangentSpace X x ⊔
            Projectivization.affineTangentSpace X y) ≤ 5) :=
  Iff.rfl

/-- Passage from a surface $S \subseteq \mathbb{P}^5_K$ satisfying Severi's hypotheses to its
projective Zariski closure $\overline{S}$. -/
theorem isClosedSeveriSurface_projZariskiClosure {K : Type*} [Field K] [CharZero K]
    {S : Set (ℙ K (Fin 6 → K))} (hS : S.Nonempty)
    (hirr : (MvPolynomial.vanishingIdeal K (Projectivization.affineCone S)).IsPrime)
    (hND : Projectivization.IsNondegenerate S)
    (hdim : Projectivization.projDim K S = 2)
    (hsmooth : ∀ x ∈ Projectivization.projZariskiClosure S,
      Projectivization.IsSmoothPoint (Projectivization.projZariskiClosure S) x)
    (hsec_lt : Projectivization.projDim K (Projectivization.secantVariety 2 S) < 5) :
    IsClosedSeveriSurface K (Projectivization.projZariskiClosure S) := by
  let X := Projectivization.projZariskiClosure S
  have hX_idem : Projectivization.projZariskiClosure X = X :=
    Projectivization.projZariskiClosure_idem S
  have hX_ne : X.Nonempty := hS.mono (Projectivization.subset_projZariskiClosure S)
  have hX_irr : (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)).IsPrime :=
    Projectivization.vanishingIdeal_affineCone_projZariskiClosure S ▸ hirr
  have hX_ND : Projectivization.IsNondegenerate X := by
    rw [Projectivization.isNondegenerate_def,
      Projectivization.Subspace.span_eq_projectivization_iSup] at hND ⊢
    refine eq_top_iff.mpr (hND.symm.le.trans (Submodule.projectivization.monotone ?_))
    exact iSup_mono fun p ↦ iSup_mono' fun hp ↦
      ⟨Projectivization.subset_projZariskiClosure S hp, le_rfl⟩
  have hcone : Projectivization.affineConeDim K X = 3 := by
    have hadd := Projectivization.projDim_add_one_eq_affineConeDim hS
    rw [Projectivization.affineConeDim_projZariskiClosure]; omega
  have htan : ∀ x ∈ X, Module.finrank K ↥(Projectivization.affineTangentSpace X x) = 3 := by
    intro x hx
    have hsm := (Projectivization.isSmoothPoint_def X x).mp (hsmooth x hx)
    exact hsm.2.trans hcone
  have hsec_ne : (Projectivization.secantVariety 2 S).Nonempty :=
    hS.mono (Projectivization.subset_secantVariety (by decide) S)
  have hsec_cone : Projectivization.affineConeDim K (Projectivization.secantVariety 2 X) ≤ 5 := by
    rw [Projectivization.secantVariety_projZariskiClosure]
    have hadd := Projectivization.projDim_add_one_eq_affineConeDim hsec_ne
    omega
  refine ⟨hX_idem, hX_ne, hX_irr, hX_ND, hcone, htan, fun x hx y hy ↦ ?_⟩
  let pts : Fin 2 → ℙ K (Fin 6 → K) := ![x, y]
  have hsm_pts : ∀ r : Fin 2,
      Projectivization.IsSmoothPoint (Projectivization.projZariskiClosure X) (pts r) := by
    intro r; rw [hX_idem]; fin_cases r <;> [exact hsmooth x hx; exact hsmooth y hy]
  have hterr := Projectivization.finrank_iSup_affineTangentSpace_le_affineConeDim_secantVariety
    hX_irr hsm_pts
  have hsup_eq : (⨆ r : Fin 2, Projectivization.affineTangentSpace X (pts r)) =
      Projectivization.affineTangentSpace X x ⊔ Projectivization.affineTangentSpace X y :=
    le_antisymm (iSup_le fun r ↦ by fin_cases r <;> [exact le_sup_left; exact le_sup_right])
      (sup_le (le_iSup (fun r ↦ Projectivization.affineTangentSpace X (pts r)) 0)
        (le_iSup (fun r ↦ Projectivization.affineTangentSpace X (pts r)) 1))
  exact (hsup_eq ▸ hterr).trans hsec_cone

private noncomputable def linearMapPullback {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]
    (e : (α → K) →ₗ[K] (β → K)) : MvPolynomial β K →ₐ[K] MvPolynomial α K :=
  aeval fun b : β ↦ ∑ a : α, C (e (Pi.single a 1) b) * MvPolynomial.X a

private lemma eval_linearMapPullback {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]
    (e : (α → K) →ₗ[K] (β → K)) (f : MvPolynomial β K) (x : α → K) :
    eval x (linearMapPullback e f) = eval (e x) f := by
  have hex : ∀ b : β, (∑ a : α, e (Pi.single a 1) b * x a) = e x b := fun b ↦ by
    conv_rhs => rw [show x = ∑ a : α, x a • Pi.single a (1 : K) by ext a; simp [Pi.single_apply]]
    simp [Finset.sum_apply, mul_comm]
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p b hp =>
    rw [map_mul, eval_mul, hp, linearMapPullback, aeval_X]
    simp [hex b]

private lemma isNondegenerate_image_map_linearEquiv_local {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (X : Set (ℙ K V)) :
    Projectivization.IsNondegenerate (Projectivization.map e.toLinearMap e.injective '' X) ↔
      Projectivization.IsNondegenerate X := by
  rw [Projectivization.isNondegenerate_def, Projectivization.isNondegenerate_def,
    Projectivization.Subspace.span_eq_projectivization_iSup,
    Projectivization.Subspace.span_eq_projectivization_iSup]
  have hiSup : (⨆ q ∈ Projectivization.map e.toLinearMap e.injective '' X, q.submodule) =
      (⨆ p ∈ X, p.submodule).map e.toLinearMap := by
    rw [iSup_image]
    simp_rw [Submodule.map_iSup]
    refine iSup_congr fun p ↦ iSup_congr fun _ ↦ ?_
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton]
  rw [hiSup, ← Submodule.projectivization.map_top, EquivLike.apply_eq_iff_eq,
    ← Submodule.projectivization.map_top, EquivLike.apply_eq_iff_eq]
  exact ⟨fun h ↦ eq_top_iff.mpr fun v _ ↦ by
      have hm : e v ∈ (⨆ p ∈ X, p.submodule).map e.toLinearMap := h.symm ▸ Submodule.mem_top
      obtain ⟨u, hu, heu⟩ := Submodule.mem_map.mp hm
      exact e.injective heu ▸ hu,
    fun h ↦ h ▸ eq_top_iff.mpr fun w _ ↦
      Submodule.mem_map.mpr ⟨e.symm w, Submodule.mem_top, e.apply_symm_apply w⟩⟩

private lemma finrank_map_linearEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Submodule K V) :
    Module.finrank K ↥(U.map e.toLinearMap) = Module.finrank K U := by
  let iso : U ≃ₗ[K] ↥(U.map e.toLinearMap) :=
    { toFun := fun x ↦ ⟨e x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨u, hu, heu⟩ := Submodule.mem_map.mp y.2
        rw [← heu]
        change e.symm (e u) ∈ U
        rwa [e.symm_apply_apply]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  exact iso.symm.finrank_eq

/-- `IsClosedSeveriSurface` is preserved under any ambient linear equivalence on $K^6$. -/
theorem isClosedSeveriSurface_image_map_linearEquiv {K : Type*} [Field K]
    (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)) {X : Set (ℙ K (Fin 6 → K))}
    (hX : IsClosedSeveriSurface K X) :
    IsClosedSeveriSurface K (Projectivization.map e.toLinearMap e.injective '' X) := by
  rcases hX with ⟨hclosed, hne, hirr, hND, hcone, htan, hsup⟩
  let X' := Projectivization.map e.toLinearMap e.injective '' X
  have hclosed' : Projectivization.projZariskiClosure X' = X' := by
    rw [Projectivization.projZariskiClosure_image_map_linearEquiv, hclosed]
  have hcomap : MvPolynomial.vanishingIdeal K (Projectivization.affineCone X') =
      Ideal.comap (linearMapPullback e.toLinearMap).toRingHom
        (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)) := by
    dsimp only [X']
    rw [Projectivization.affineCone_image_map_linearEquiv]
    ext f
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_eq_eval, eval_linearMapPullback]
    exact ⟨fun h v hv ↦ h (e v) ⟨v, hv, rfl⟩, by rintro h _ ⟨v, hv, rfl⟩; exact h v hv⟩
  have hirr' : (MvPolynomial.vanishingIdeal K (Projectivization.affineCone X')).IsPrime :=
    hcomap ▸ hirr.comap _
  refine ⟨hclosed', hne.image _, hirr',
    (isNondegenerate_image_map_linearEquiv_local e X).mpr hND,
    (Projectivization.affineConeDim_image_map_linearEquiv e X).trans hcone, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Projectivization.affineTangentSpace_image_map_linearEquiv, finrank_map_linearEquiv]
    exact htan x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Projectivization.affineTangentSpace_image_map_linearEquiv,
      Projectivization.affineTangentSpace_image_map_linearEquiv, ← Submodule.map_sup,
      finrank_map_linearEquiv]
    exact hsup x hx y hy

/-- For any two points $x, y \in X$ on a `IsClosedSeveriSurface`, the intersection
$\widehat{T}_x X \cap \widehat{T}_y X$ has dimension at least $1$. -/
theorem one_le_finrank_inf_affineTangentSpace {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {x y : ℙ K (Fin 6 → K)} (hx : x ∈ X) (hy : y ∈ X) :
    1 ≤ Module.finrank K ↥(Projectivization.affineTangentSpace X x ⊓
      Projectivization.affineTangentSpace X y) := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Projectivization.affineTangentSpace X x) (Projectivization.affineTangentSpace X y)
  have hx3 := hX.2.2.2.2.2.1 x hx
  have hy3 := hX.2.2.2.2.2.1 y hy
  have hle5 := hX.2.2.2.2.2.2 x hx y hy
  omega

/-- For a nondegenerate projective subset $X \subseteq \mathbb{P}_K(V)$, the $K$-linear span of
`affineCone X` is all of $V$. -/
theorem span_affineCone_eq_top_of_isNondegenerate {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {X : Set (ℙ K V)} (hND : Projectivization.IsNondegenerate X) :
    Submodule.span K (Projectivization.affineCone X) = ⊤ := by
  rw [Projectivization.isNondegenerate_def,
    Projectivization.Subspace.span_eq_projectivization_iSup,
    ← Submodule.projectivization.map_top, EquivLike.apply_eq_iff_eq] at hND
  refine eq_top_iff.mpr (hND.symm.le.trans (iSup₂_le fun p hp ↦ ?_))
  rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span (Projectivization.rep_mem_affineCone_iff.mpr hp)

/-- Membership in the affine cone of a Zariski-closed projective subset is equivalent to vanishing
of all polynomials in the affine-cone vanishing ideal. -/
theorem mem_affineCone_iff_forall_vanishingIdeal {K ι : Type*} [Field K]
    {X : Set (ℙ K (ι → K))} (hclosed : Projectivization.projZariskiClosure X = X)
    {v : ι → K} :
    v ∈ Projectivization.affineCone X ↔
      ∀ f ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X), eval v f = 0 := by
  conv_lhs => rw [← hclosed, Projectivization.affineCone_projZariskiClosure,
    MvPolynomial.mem_zariskiClosure_iff]
  simp [MvPolynomial.mem_vanishingIdeal_iff, aeval_eq_eval]

/-- Every `IsClosedSeveriSurface` has some coordinate $X_{j_0}$ not in its affine-cone vanishing
ideal. -/
theorem exists_coord_notMem_vanishingIdeal {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X) :
    ∃ j₀ : Fin 6,
      (MvPolynomial.X j₀ : MvPolynomial (Fin 6) K) ∉
        MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  obtain ⟨x, hx⟩ := hX.2.1
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp x.rep_ne_zero
  refine ⟨j₀, fun hmem ↦ hj₀ ?_⟩
  simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hmem x.rep
    (Projectivization.rep_mem_affineCone_iff.mpr hx)

/-- Any polynomial $h \notin I(\widehat{X})$ admits a nonzero cone vector $v \in \widehat{X}$ with
`eval v h ≠ 0`. -/
theorem exists_cone_ne_zero_eval_ne_zero {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {h : MvPolynomial (Fin 6) K}
    (hh : h ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)) :
    ∃ v ∈ Projectivization.affineCone X, v ≠ 0 ∧ eval v h ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := exists_coord_notMem_vanishingIdeal hX
  have hprod : MvPolynomial.X j₀ * h ∉
      MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := fun hm ↦
    (hX.2.2.1.mem_or_mem hm).elim hj₀ hh
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hprod; push Not at hprod
  obtain ⟨v, hv, hne⟩ := hprod
  rw [aeval_eq_eval, map_mul, eval_X] at hne
  exact ⟨v, hv, fun hv0 ↦ left_ne_zero_of_mul hne (by simp [hv0]), right_ne_zero_of_mul hne⟩

/-- Any proper subspace $W \le K^6$ ($\dim W < 6$) is contained in the kernel of a linear form
whose associated linear polynomial does not lie in $I(\widehat{X})$. -/
theorem exists_linearForm_notMem_vanishingIdeal_of_finrank_lt {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hND : Projectivization.IsNondegenerate X)
    {W : Submodule K (Fin 6 → K)} (hW : Module.finrank K W < 6) :
    ∃ (ℓ : (Fin 6 → K) →ₗ[K] K) (L : MvPolynomial (Fin 6) K),
      W ≤ LinearMap.ker ℓ ∧ (∀ v : Fin 6 → K, eval v L = ℓ v) ∧
      L ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW; omega
  obtain ⟨v₀, -, hv₀W⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)
  obtain ⟨q_dual, hq0⟩ := Module.Projective.exists_dual_eq_one K
    (mt (Submodule.Quotient.mk_eq_zero W).mp hv₀W)
  let ℓ : (Fin 6 → K) →ₗ[K] K := q_dual.comp W.mkQ
  have hW_ker : W ≤ LinearMap.ker ℓ := fun w hw ↦ by
    change q_dual (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
  have hℓ_v₀ : ℓ v₀ = 1 := hq0
  let L : MvPolynomial (Fin 6) K := ∑ i : Fin 6, C (ℓ (Pi.single i 1)) * MvPolynomial.X i
  have hevL : ∀ v : Fin 6 → K, eval v L = ℓ v := fun v ↦ by
    conv_rhs => rw [show v = ∑ i : Fin 6, v i • Pi.single i (1 : K) by
      ext i; simp [Pi.single_apply]]
    simp [L, map_sum, mul_comm]
  refine ⟨ℓ, L, hW_ker, hevL, fun hmem ↦ ?_⟩
  have hspan_le : Submodule.span K (Projectivization.affineCone X) ≤ LinearMap.ker ℓ :=
    Submodule.span_le.mpr fun v hv ↦ LinearMap.mem_ker.mpr <| by
      rw [← hevL]; simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hmem v hv
  rw [span_affineCone_eq_top_of_isNondegenerate hND] at hspan_le
  have h0 : ℓ v₀ = 0 := hspan_le Submodule.mem_top
  rw [hℓ_v₀] at h0; exact one_ne_zero h0

/-- Over an infinite field, every homogeneous component of $f \in I(\widehat{X})$ belongs to
$I(\widehat{X})$. -/
theorem homogeneousComponent_mem_vanishingIdeal_affineCone {K ι : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (ι → K))}
    {f : MvPolynomial ι K}
    (hf : f ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)) (d : ℕ) :
    MvPolynomial.homogeneousComponent d f ∈
      MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
  intro v hv; rw [aeval_eq_eval]
  by_cases hd : d ≤ f.totalDegree
  · let P : Polynomial K := ∑ k ∈ Finset.range (f.totalDegree + 1),
      Polynomial.monomial k (eval v (MvPolynomial.homogeneousComponent k f))
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
      Set.infinite_univ.mono fun t _ ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, show P.eval t = eval (t • v) f by
          conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
          rw [map_sum, show P.eval t = Polynomial.evalRingHom t P from rfl, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
            (MvPolynomial.homogeneousComponent_isHomogeneous k f).eval_smul, mul_comm]]
        simpa [aeval_eq_eval] using hf _ (Projectivization.smul_mem_affineCone t hv)
    have hcoeff : P.coeff d = eval v (MvPolynomial.homogeneousComponent d f) := by
      rw [show P.coeff d = Polynomial.lcoeff K d P from rfl, map_sum, Finset.sum_eq_single d]
      · simp
      · intro b _ hbd
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, ite_eq_right hbd]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).elim
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  · rw [MvPolynomial.homogeneousComponent_eq_zero d f (Nat.lt_of_not_ge hd), map_zero]

private lemma cone_mem_affineTangentSpace_mk {K : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (Fin 6 → K))} (hclosed : Projectivization.projZariskiClosure X = X)
    {u : Fin 6 → K} (huC : u ∈ Projectivization.affineCone X) (hu0 : u ≠ 0) :
    u ∈ Projectivization.affineTangentSpace X (Projectivization.mk K u hu0) := by
  let p := Projectivization.mk K u hu0
  have hpX : p ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hu0).mp huC
  have hrep := Projectivization.rep_mem_affineTangentSpace (hclosed.symm ▸ hpX)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp p.mk_rep
  have hc0 : c ≠ 0 := fun h0 ↦ p.rep_ne_zero (by rw [← hc, h0, zero_smul])
  have hu_eq : u = c⁻¹ • p.rep := by rw [← hc, inv_smul_smul₀ hc0]
  change u ∈ Projectivization.affineTangentSpace X p
  rw [hu_eq]
  exact Submodule.smul_mem _ c⁻¹ hrep

end ClosedSeveriSurface

section UniversalApexAndPair

private lemma derivative_aeval_line {K ι : Type*} [CommRing K] [Fintype ι]
    (a v : ι → K) (f : MvPolynomial ι K) :
    Polynomial.derivative
        (aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) f) =
      aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
        (∑ i : ι, pderiv i f * C (v i)) := by
  classical
  let φ : MvPolynomial ι K →ₐ[K] Polynomial K :=
    aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
  change Polynomial.derivative (φ f) = φ (∑ i : ι, pderiv i f * C (v i))
  induction f using MvPolynomial.induction_on with
  | C c => simp [φ]
  | add p q hp hq => simp [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp]
    have hφX : φ (MvPolynomial.X j) = Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X := by
      simp [φ]
    have hdX : Polynomial.derivative (φ (MvPolynomial.X j)) = Polynomial.C (v j) := by
      rw [hφX]; simp
    rw [hdX]
    have hsum : (∑ i : ι, pderiv i (p * MvPolynomial.X j) * C (v i)) =
        (∑ i : ι, pderiv i p * C (v i)) * MvPolynomial.X j + p * C (v j) := by
      simp only [pderiv_mul, add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp [pderiv_X, Pi.single_apply]
    rw [hsum, map_add, map_mul, map_mul, show φ (C (v j)) = Polynomial.C (v j) by simp [φ]]

private lemma iterate_derivative_aeval_line {K ι : Type*} [CommRing K] [Fintype ι]
    (a v : ι → K) (n : ℕ) (f : MvPolynomial ι K) :
    (Polynomial.derivative^[n])
        (aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) f) =
      aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
        ((fun g : MvPolynomial ι K ↦ ∑ i : ι, pderiv i g * C (v i))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_aeval_line, ih]

private lemma sum_pderiv_mul_eq_zero_of_all_line {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    {A : Set (ι → K)} {a v : ι → K}
    (hall : ∀ s : K, a + s • v ∈ A)
    {f : MvPolynomial ι K} (hf : f ∈ MvPolynomial.vanishingIdeal K A) :
    ∑ i : ι, eval a (pderiv i f) * v i = 0 := by
  let g : ι → Polynomial K := fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hg0 : aeval g f = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.infinite_univ.mono fun s _ ↦ by
      have hev := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval s)) f
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval, g,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hev,
        show (fun i ↦ a i + v i * s) = a + s • v by ext i; simp [mul_comm]]
      simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hf _ (hall s)
  have hd := congrArg (fun p : Polynomial K ↦ Polynomial.eval 0 (Polynomial.derivative p)) hg0
  rw [derivative_aeval_line] at hd
  have hev0 := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval (0 : K)))
    (∑ i : ι, pderiv i f * C (v i))
  simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval, g,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
    add_zero] at hev0
  have heval_a : eval (fun i ↦ a i) (∑ i : ι, pderiv i f * C (v i)) =
      ∑ i : ι, eval a (pderiv i f) * v i := by simp [map_sum]
  rw [Polynomial.derivative_zero, Polynomial.eval_zero, hev0, heval_a] at hd
  exact hd

/-- **Universal Apex Exclusion**: on a `IsClosedSeveriSurface` in characteristic zero, for every
nonzero vector $v_0 \in K^6$ and every $h \notin I(\widehat{X})$, there exists a nonzero cone
point $v \in \widehat{X}$ with `eval v h ≠ 0` and $v_0 \notin \widehat{T}_{[v]} X$. -/
theorem not_forall_mem_affineTangentSpace_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {v₀ : Fin 6 → K} (hv₀ : v₀ ≠ 0)
    {h : MvPolynomial (Fin 6) K}
    (hh : h ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)) :
    ∃ v ∈ Projectivization.affineCone X, ∃ hv : v ≠ 0,
      eval v h ≠ 0 ∧ v₀ ∉ Projectivization.affineTangentSpace X (Projectivization.mk K v hv) := by
  by_contra hall
  push Not at hall
  let cone := Projectivization.affineCone X
  let I := MvPolynomial.vanishingIdeal K cone
  obtain ⟨j₀, hj₀⟩ := exists_coord_notMem_vanishingIdeal hX
  let D : MvPolynomial (Fin 6) K → MvPolynomial (Fin 6) K :=
    fun f ↦ ∑ i : Fin 6, pderiv i f * MvPolynomial.C (v₀ i)
  have hD_mem : ∀ f ∈ I, D f ∈ I := fun f hf ↦ by
    have hmul : MvPolynomial.X j₀ * (h * D f) ∈ I :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
        rw [aeval_eq_eval, map_mul, map_mul, eval_X]
        by_cases hv_zero : v = 0
        · subst hv_zero; simp
        · by_cases hvh : eval v h = 0
          · simp [hvh]
          · have hmemT := hall v hv hv_zero hvh
            rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq
              X hv_zero rfl, MvPolynomial.mem_zariskiTangentSubspace_iff] at hmemT
            have h0 := congrFun hmemT ⟨f, hf⟩
            simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply] at h0
            have hevD : eval v (D f) = ∑ i : Fin 6, eval v (pderiv i f) * v₀ i := by
              simp [D, map_sum]
            rw [hevD, h0, mul_zero, mul_zero]
    rcases hX.2.2.1.mem_or_mem hmul with hj | hrest
    · exact (hj₀ hj).elim
    · exact (hX.2.2.1.mem_or_mem hrest).resolve_left hh
  have hD_iter : ∀ (n : ℕ) {f : MvPolynomial (Fin 6) K}, f ∈ I → (D^[n] f) ∈ I := by
    intro n
    induction n with
    | zero => intro f hf; exact hf
    | succ n ih => intro f hf; rw [Function.iterate_succ_apply']; exact hD_mem _ (ih hf)
  have hshift : ∀ v ∈ cone, ∀ t : K, v + t • v₀ ∈ cone := fun v hv t ↦ by
    rw [mem_affineCone_iff_forall_vanishingIdeal hX.1]
    intro f hf
    let g : Fin 6 → Polynomial K :=
      fun i ↦ Polynomial.C (v i) + Polynomial.C (v₀ i) * Polynomial.X
    have hg_zero : aeval g f = 0 := by
      ext n
      rw [Polynomial.coeff_zero]
      have hcoeff := Polynomial.coeff_iterate_derivative (k := n) (aeval g f) 0
      rw [zero_add, Nat.descFactorial_self, iterate_derivative_aeval_line] at hcoeff
      have hev0 := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval (0 : K))) (D^[n] f)
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval, g,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
        add_zero] at hev0
      have hvan : eval v (D^[n] f) = 0 := by
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp (hD_iter n hf) v hv
      rw [Polynomial.coeff_zero_eq_eval_zero, hev0,
        show (fun i ↦ v i) = v from rfl, hvan, nsmul_eq_mul] at hcoeff
      exact (mul_eq_zero.mp hcoeff.symm).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hevt := AlgHom.congr_fun (comp_aeval g (Polynomial.aeval t)) f
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval, g,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hevt
    rw [show v + t • v₀ = fun i ↦ v i + v₀ i * t by ext i; simp [mul_comm], ← hevt, hg_zero,
      Polynomial.eval_zero]
  have hv₀_memC : v₀ ∈ cone := by
    simpa using hshift 0 (Projectivization.zero_mem_affineCone X) 1
  let p₀ := Projectivization.mk K v₀ hv₀
  have hp₀_memX : p₀ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hv₀).mp hv₀_memC
  have hC_sub_T : cone ⊆ (Projectivization.affineTangentSpace X p₀ : Set (Fin 6 → K)) :=
    fun w hw ↦ by
      change w ∈ Projectivization.affineTangentSpace X p₀
      rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hv₀ rfl,
        MvPolynomial.mem_zariskiTangentSubspace_iff]
      ext ⟨f, hf⟩
      have hline : ∀ s : K, v₀ + s • w ∈ cone := fun s ↦ by
        by_cases hs : s = 0
        · subst hs; simpa using hv₀_memC
        · have h1 : w + s⁻¹ • v₀ ∈ cone := hshift w hw s⁻¹
          have h2 := Projectivization.smul_mem_affineCone s h1
          rwa [smul_add, smul_inv_smul₀ hs, add_comm] at h2
      simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] using
        sum_pderiv_mul_eq_zero_of_all_line hline hf
  have hspan_le : Submodule.span K cone ≤ Projectivization.affineTangentSpace X p₀ :=
    Submodule.span_le.mpr hC_sub_T
  rw [span_affineCone_eq_top_of_isNondegenerate hX.2.2.2.1] at hspan_le
  have hdim6 : 6 ≤ Module.finrank K ↥(Projectivization.affineTangentSpace X p₀) := by
    have h := Submodule.finrank_mono hspan_le
    rwa [finrank_top, Module.finrank_fin_fun] at h
  have hdim3 := hX.2.2.2.2.2.1 p₀ hp₀_memX
  omega

private lemma exists_submatrix_row_li_local {K α β : Type*} [Field K] [Finite α] [Fintype β]
    (M : Matrix α β K) :
    ∃ e : Fin M.rank → α, LinearIndependent K (M.submatrix e id).row := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.row)
  let : Fintype s := ((Set.finite_range M.row).subset hs_sub).fintype
  have hcard : Fintype.card s = M.rank := by
    have h := finrank_span_eq_card hs_li
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, ← M.rank_eq_finrank_span_row,
      eq_comm] at h
  let eqv : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose e he using fun a : Fin M.rank ↦ hs_sub (eqv a).2
  exact ⟨e, (by ext a j; exact congrFun (he a) j :
      (M.submatrix e id).row = fun a ↦ (eqv a).1) ▸
    hs_li.comp eqv eqv.injective⟩

private lemma exists_submatrix_det_ne_zero_of_rank_eq {K α β : Type*} [Field K] [Finite α]
    [Fintype β] {M : Matrix α β K} {r : ℕ} (hr : M.rank = r) :
    ∃ (e₁ : Fin r → α) (e₂ : Fin r → β), (M.submatrix e₁ e₂).det ≠ 0 := by
  classical
  obtain ⟨e₁', hli₁⟩ := exists_submatrix_row_li_local M
  let e₁ := e₁' ∘ finCongr hr.symm
  let B := M.submatrix e₁ id
  have hB_li : LinearIndependent K B.row := hli₁.comp (finCongr hr.symm) (finCongr _).injective
  have hB_rk : B.transpose.rank = r := by
    rw [Matrix.rank_transpose, B.rank_eq_finrank_span_row, finrank_span_eq_card hB_li,
      Fintype.card_fin]
  obtain ⟨e₂', hli₂⟩ := exists_submatrix_row_li_local B.transpose
  refine ⟨e₁, e₂' ∘ finCongr hB_rk.symm, ?_⟩
  rw [← Matrix.det_transpose]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp
    (hli₂.comp (finCongr hB_rk.symm) (finCongr _).injective))

private lemma rank_ge_of_submatrix_det_ne_zero {K α β : Type*} [Field K] [Finite α] [Fintype β]
    {M : Matrix α β K} {r : ℕ} {e₁ : Fin r → α} {e₂ : Fin r → β}
    (hdet : (M.submatrix e₁ e₂).det ≠ 0) : r ≤ M.rank := by
  have := Fintype.ofFinite α
  have hli := Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hdet)
  have h1 : r = (M.submatrix e₁ e₂).rank := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : (M.submatrix e₁ e₂).rank ≤ (M.submatrix e₁ id).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦ ⟨e₂ b, hb⟩)
  refine h1.le.trans (h2.trans ?_)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨e₁ a, ha⟩)

/-- Every nonempty Zariski-open cone locus $\{v \in \widehat{X} \setminus \{0\} : h(v) \neq 0\}$
contains a pair $v_{00}, v_{11}$ whose affine tangent spaces span a $5$-dimensional hyperplane and
satisfy $v_{00} \notin \widehat{T}_{[v_{11}]} X$ and $v_{11} \notin \widehat{T}_{[v_{00}]} X$. -/
theorem exists_pair_cone_finrank_sup_eq_five {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {h : MvPolynomial (Fin 6) K}
    (hh : h ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X)) :
    ∃ (v₀₀ v₁₁ : Fin 6 → K) (hv₀₀ : v₀₀ ≠ 0) (hv₁₁ : v₁₁ ≠ 0),
      v₀₀ ∈ Projectivization.affineCone X ∧ v₁₁ ∈ Projectivization.affineCone X ∧
      eval v₀₀ h ≠ 0 ∧ eval v₁₁ h ≠ 0 ∧
      Module.finrank K ↥(Projectivization.affineTangentSpace X (Projectivization.mk K v₀₀ hv₀₀) ⊔
        Projectivization.affineTangentSpace X (Projectivization.mk K v₁₁ hv₁₁)) = 5 ∧
      v₀₀ ∉ Projectivization.affineTangentSpace X (Projectivization.mk K v₁₁ hv₁₁) ∧
      v₁₁ ∉ Projectivization.affineTangentSpace X (Projectivization.mk K v₀₀ hv₀₀) := by
  classical
  let cone := Projectivization.affineCone X
  let I := MvPolynomial.vanishingIdeal K cone
  have h1_notI : (1 : MvPolynomial (Fin 6) K) ∉ I := fun h1 ↦ one_ne_zero (α := K) <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp h1 0
      (Projectivization.zero_mem_affineCone X)
  have hex5 : ∃ (u₀ u₁ : Fin 6 → K) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0),
      u₀ ∈ cone ∧ u₁ ∈ cone ∧
      Module.finrank K ↥(Projectivization.affineTangentSpace X (Projectivization.mk K u₀ hu₀) ⊔
        Projectivization.affineTangentSpace X (Projectivization.mk K u₁ hu₁)) = 5 := by
    by_contra hall4
    push Not at hall4
    have hle4 : ∀ (u v : Fin 6 → K) (hu : u ≠ 0) (hv : v ≠ 0), u ∈ cone → v ∈ cone →
        Module.finrank K ↥(Projectivization.affineTangentSpace X (Projectivization.mk K u hu) ⊔
          Projectivization.affineTangentSpace X (Projectivization.mk K v hv)) ≤ 4 := by
      intro u v hu hv huC hvC
      have hle5 := hX.2.2.2.2.2.2 _ ((Projectivization.mem_affineCone_iff_mk_mem hu).mp huC)
        _ ((Projectivization.mem_affineCone_iff_mk_mem hv).mp hvC)
      have hne5 := hall4 u v hu hv huC hvC
      omega
    obtain ⟨u₁, hu₁C, hu₁0, _⟩ := exists_cone_ne_zero_eval_ne_zero hX h1_notI
    let p₁ := Projectivization.mk K u₁ hu₁0
    have hp₁X : p₁ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hu₁0).mp hu₁C
    have hu₁_memT₁ : u₁ ∈ Projectivization.affineTangentSpace X p₁ :=
      cone_mem_affineTangentSpace_mk hX.1 hu₁C hu₁0
    obtain ⟨u₂, hu₂C, hu₂0, -, hu₁_not_T₂⟩ :=
      not_forall_mem_affineTangentSpace_of_ne_zero hX hu₁0 h1_notI
    let p₂ := Projectivization.mk K u₂ hu₂0
    have hp₂X : p₂ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hu₂0).mp hu₂C
    let T₁ := Projectivization.affineTangentSpace X p₁
    let T₂ := Projectivization.affineTangentSpace X p₂
    have hT₁_dim : Module.finrank K T₁ = 3 := hX.2.2.2.2.2.1 p₁ hp₁X
    have hT₂_dim : Module.finrank K T₂ = 3 := hX.2.2.2.2.2.1 p₂ hp₂X
    have hnot_le : ¬ T₁ ≤ T₂ := fun hle ↦ hu₁_not_T₂ (hle hu₁_memT₁)
    have hlt_sup : T₂ < T₁ ⊔ T₂ := lt_of_le_of_ne le_sup_right fun heq ↦
      hnot_le (le_sup_left.trans heq.symm.le)
    have hgt3 : 3 < Module.finrank K ↥(T₁ ⊔ T₂) :=
      hT₂_dim ▸ Submodule.finrank_lt_finrank_of_lt hlt_sup
    have hle4_12 : Module.finrank K ↥(T₁ ⊔ T₂) ≤ 4 := hle4 u₁ u₂ hu₁0 hu₂0 hu₁C hu₂C
    have _hW_dim : Module.finrank K ↥(T₁ ⊔ T₂) = 4 := by omega
    have hL_dim : Module.finrank K ↥(T₁ ⊓ T₂) = 2 := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq T₁ T₂; omega
    obtain ⟨w₀, hw₀_mem, hw₀0⟩ : ∃ w₀ ∈ T₁ ⊓ T₂, w₀ ≠ 0 := by
      by_contra hbot; push Not at hbot
      have heq_bot : T₁ ⊓ T₂ = ⊥ :=
        eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hbot x hx
      rw [heq_bot, finrank_bot] at hL_dim; omega
    obtain ⟨ℓW, LW, hW_ker, hevLW, hLW_notI⟩ :=
      exists_linearForm_notMem_vanishingIdeal_of_finrank_lt hX.2.2.2.1 (W := T₁ ⊔ T₂) (by omega)
    obtain ⟨u₃, hu₃C, hu₃0, hLW₃, hw₀_not_T₃⟩ :=
      not_forall_mem_affineTangentSpace_of_ne_zero hX hw₀0 hLW_notI
    let p₃ := Projectivization.mk K u₃ hu₃0
    have hp₃X : p₃ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hu₃0).mp hu₃C
    let T₃ := Projectivization.affineTangentSpace X p₃
    have hT₃_dim : Module.finrank K T₃ = 3 := hX.2.2.2.2.2.1 p₃ hp₃X
    have hu₃_memT₃ : u₃ ∈ T₃ := cone_mem_affineTangentSpace_mk hX.1 hu₃C hu₃0
    have hu₃_not_W : u₃ ∉ T₁ ⊔ T₂ := fun hm ↦ hLW₃ ((hevLW u₃).trans (hW_ker hm))
    have hinf_lt : T₃ ⊓ (T₁ ⊔ T₂) < T₃ := lt_of_le_of_ne inf_le_left fun heq ↦
      hu₃_not_W ((heq ▸ hu₃_memT₃).2)
    have hinf_le2 : Module.finrank K ↥(T₃ ⊓ (T₁ ⊔ T₂)) ≤ 2 := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hinf_lt; omega
    have h13_ge2 : 2 ≤ Module.finrank K ↥(T₁ ⊓ T₃) := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq T₁ T₃
      have hle : Module.finrank K ↥(T₁ ⊔ T₃) ≤ 4 := hle4 u₁ u₃ hu₁0 hu₃0 hu₁C hu₃C
      omega
    have h23_ge2 : 2 ≤ Module.finrank K ↥(T₂ ⊓ T₃) := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq T₂ T₃
      have hle : Module.finrank K ↥(T₂ ⊔ T₃) ≤ 4 := hle4 u₂ u₃ hu₂0 hu₃0 hu₂C hu₃C
      omega
    have hsub1 : T₁ ⊓ T₃ ≤ T₃ ⊓ (T₁ ⊔ T₂) :=
      le_inf inf_le_right (inf_le_left.trans le_sup_left)
    have hsub2 : T₂ ⊓ T₃ ≤ T₃ ⊓ (T₁ ⊔ T₂) :=
      le_inf inf_le_right (inf_le_left.trans le_sup_right)
    have heq1 : T₁ ⊓ T₃ = T₃ ⊓ (T₁ ⊔ T₂) := Submodule.eq_of_le_of_finrank_eq hsub1
      (le_antisymm (Submodule.finrank_mono hsub1) (hinf_le2.trans h13_ge2))
    have heq2 : T₂ ⊓ T₃ = T₃ ⊓ (T₁ ⊔ T₂) := Submodule.eq_of_le_of_finrank_eq hsub2
      (le_antisymm (Submodule.finrank_mono hsub2) (hinf_le2.trans h23_ge2))
    have hle_L : T₃ ⊓ (T₁ ⊔ T₂) ≤ T₁ ⊓ T₂ :=
      le_inf ((heq1.symm.le).trans inf_le_left) ((heq2.symm.le).trans inf_le_left)
    have hdim_eq2 : Module.finrank K ↥(T₃ ⊓ (T₁ ⊔ T₂)) = 2 :=
      le_antisymm hinf_le2 (h13_ge2.trans (Submodule.finrank_mono hsub1))
    have heqL : T₃ ⊓ (T₁ ⊔ T₂) = T₁ ⊓ T₂ :=
      Submodule.eq_of_le_of_finrank_eq hle_L (hdim_eq2.trans hL_dim.symm)
    exact hw₀_not_T₃ ((heqL.symm ▸ hw₀_mem).1)
  obtain ⟨u₀, u₁, hu₀, hu₁, hu₀C, hu₁C, hsup5⟩ := hex5
  have hd_eq : ((ringKrullDim (MvPolynomial (Fin 6) K ⧸ I)).unbotD 0).toNat = 3 := by
    rw [← Projectivization.affineConeDim_def]; exact hX.2.2.2.2.1
  have hu₀_sm : Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) u₀) =
      ((ringKrullDim (MvPolynomial (Fin 6) K ⧸ I)).unbotD 0).toNat := by
    rw [← Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hu₀ rfl, hd_eq]
    exact hX.2.2.2.2.2.1 _ ((Projectivization.mem_affineCone_iff_mk_mem hu₀).mp hu₀C)
  have hu₁_sm : Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) u₁) =
      ((ringKrullDim (MvPolynomial (Fin 6) K ⧸ I)).unbotD 0).toNat := by
    rw [← Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hu₁ rfl, hd_eq]
    exact hX.2.2.2.2.2.1 _ ((Projectivization.mem_affineCone_iff_mk_mem hu₁).mp hu₁C)
  obtain ⟨Δ₀, w₀_raw, hΔ₀_u₀, hw₀_raw⟩ :=
    MvPolynomial.exists_local_poly_tangentBasis_of_finrank_eq cone hX.2.2.1 hu₀_sm
  obtain ⟨Δ₁, w₁_raw, hΔ₁_u₁, hw₁_raw⟩ :=
    MvPolynomial.exists_local_poly_tangentBasis_of_finrank_eq cone hX.2.2.1 hu₁_sm
  let w₀ : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K := w₀_raw ∘ finCongr hd_eq.symm
  let w₁ : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K := w₁_raw ∘ finCongr hd_eq.symm
  have hw₀_span : ∀ q ∈ cone, eval q Δ₀ ≠ 0 → ∀ hq : q ≠ 0,
      Projectivization.affineTangentSpace X (Projectivization.mk K q hq) =
        Submodule.span K (Set.range fun s : Fin 3 ↦ fun i ↦ eval q (w₀ s i)) := by
    intro q hqC hqΔ hq0
    rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hq0 rfl,
      (hw₀_raw q hqC hqΔ).2]
    congr 1; ext v; simp only [Set.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(finCongr hd_eq.symm).symm y, by simpa [w₀] using hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨finCongr hd_eq.symm y, hy⟩⟩
  have hw₁_span : ∀ q ∈ cone, eval q Δ₁ ≠ 0 → ∀ hq : q ≠ 0,
      Projectivization.affineTangentSpace X (Projectivization.mk K q hq) =
        Submodule.span K (Set.range fun s : Fin 3 ↦ fun i ↦ eval q (w₁ s i)) := by
    intro q hqC hqΔ hq0
    rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hq0 rfl,
      (hw₁_raw q hqC hqΔ).2]
    congr 1; ext v; simp only [Set.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(finCongr hd_eq.symm).symm y, by simpa [w₁] using hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨finCongr hd_eq.symm y, hy⟩⟩
  let M_pair (x y : Fin 6 → K) : Matrix (Fin 3 ⊕ Fin 3) (Fin 6) K :=
    Matrix.of (Sum.elim (fun s i ↦ eval x (w₀ s i)) (fun s i ↦ eval y (w₁ s i)))
  have hrow_pair : ∀ (x y : Fin 6 → K) (hx : x ≠ 0) (hy : y ≠ 0),
      x ∈ cone → y ∈ cone → eval x Δ₀ ≠ 0 → eval y Δ₁ ≠ 0 →
      (M_pair x y).rank =
        Module.finrank K ↥(Projectivization.affineTangentSpace X (Projectivization.mk K x hx) ⊔
          Projectivization.affineTangentSpace X (Projectivization.mk K y hy)) := by
    intro x y hx hy hxC hyC hxΔ hyΔ
    rw [Matrix.rank_eq_finrank_span_row]
    have hspan_pair : Submodule.span K (Set.range (M_pair x y).row) =
        Projectivization.affineTangentSpace X (Projectivization.mk K x hx) ⊔
          Projectivization.affineTangentSpace X (Projectivization.mk K y hy) := by
      rw [hw₀_span x hxC hxΔ hx, hw₁_span y hyC hyΔ hy, ← Submodule.span_union]
      congr 1; ext v; simp only [Set.mem_range, Set.mem_union]; constructor
      · rintro ⟨s | s, rfl⟩
        · exact Or.inl ⟨s, rfl⟩
        · exact Or.inr ⟨s, rfl⟩
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact ⟨Sum.inl s, rfl⟩
        · exact ⟨Sum.inr s, rfl⟩
    rw [hspan_pair]
  have hrk_u₀_u₁ : (M_pair u₀ u₁).rank = 5 :=
    (hrow_pair u₀ u₁ hu₀ hu₁ hu₀C hu₁C hΔ₀_u₀ hΔ₁_u₁).trans hsup5
  obtain ⟨e₁, e₂, hdet_u₀_u₁⟩ := exists_submatrix_det_ne_zero_of_rank_eq hrk_u₀_u₁
  let M_y : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun a b ↦ match e₁ a with
      | Sum.inl s => C (eval u₀ (w₀ s (e₂ b)))
      | Sum.inr s => w₁ s (e₂ b)
  have hMy_eval : ∀ y : Fin 6 → K, eval y M_y.det = ((M_pair u₀ y).submatrix e₁ e₂).det := by
    intro y
    rw [RingHom.map_det]
    congr 1; ext a b; cases h : e₁ a <;> simp [M_y, M_pair, h]
  have hMy_notI : M_y.det ∉ I := fun hm ↦ hdet_u₀_u₁ <| (hMy_eval u₁).symm.trans <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm u₁ hu₁C
  have hΔ₁_notI : Δ₁ ∉ I := fun hm ↦ hΔ₁_u₁ <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm u₁ hu₁C
  obtain ⟨ℓ₀, L₀, hT₀_ker, hevL₀, hL₀_notI⟩ :=
    exists_linearForm_notMem_vanishingIdeal_of_finrank_lt hX.2.2.2.1
      (W := Projectivization.affineTangentSpace X (Projectivization.mk K u₀ hu₀))
      (by rw [hX.2.2.2.2.2.1 _ ((Projectivization.mem_affineCone_iff_mk_mem hu₀).mp hu₀C)]; omega)
  have hprod₁ : h * Δ₁ * M_y.det * L₀ ∉ I := fun hm ↦ by
    rcases hX.2.2.1.mem_or_mem hm with h123 | h4
    · rcases hX.2.2.1.mem_or_mem h123 with h12 | h3
      · exact (hX.2.2.1.mem_or_mem h12).elim hh hΔ₁_notI
      · exact hMy_notI h3
    · exact hL₀_notI h4
  obtain ⟨v₁₁, hv₁₁C, hv₁₁, hprod₁_ev⟩ := exists_cone_ne_zero_eval_ne_zero hX hprod₁
  simp only [map_mul] at hprod₁_ev
  have hv₁₁_h : eval v₁₁ h ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod₁_ev))
  have hv₁₁_Δ₁ : eval v₁₁ Δ₁ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod₁_ev))
  have hv₁₁_det : ((M_pair u₀ v₁₁).submatrix e₁ e₂).det ≠ 0 := by
    rw [← hMy_eval]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hprod₁_ev)
  have hv₁₁_L₀ : eval v₁₁ L₀ ≠ 0 := right_ne_zero_of_mul hprod₁_ev
  have hv₁₁_not_Tu₀ :
      v₁₁ ∉ Projectivization.affineTangentSpace X (Projectivization.mk K u₀ hu₀) :=
    fun hm ↦ hv₁₁_L₀ ((hevL₀ v₁₁).trans (hT₀_ker hm))
  let N_mat (x : Fin 6 → K) : Matrix (Option (Fin 3)) (Fin 6) K :=
    Matrix.of (Option.elim' v₁₁ fun s i ↦ eval x (w₀ s i))
  have hN_rk4 : (N_mat u₀).rank = 4 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hspanN : Submodule.span K (Set.range (N_mat u₀).row) =
        (K ∙ v₁₁) ⊔ Projectivization.affineTangentSpace X (Projectivization.mk K u₀ hu₀) := by
      rw [hw₀_span u₀ hu₀C hΔ₀_u₀ hu₀, ← Submodule.span_union]
      congr 1; ext v; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]; constructor
      · rintro ⟨(_ | s), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨s, rfl⟩
      · rintro (rfl | ⟨s, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some s, rfl⟩
    rw [hspanN]
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v₁₁)
      (Projectivization.affineTangentSpace X (Projectivization.mk K u₀ hu₀))
    have hinf0 : (K ∙ v₁₁) ⊓
        Projectivization.affineTangentSpace X (Projectivization.mk K u₀ hu₀) = ⊥ :=
      eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
        by_cases hc : c = 0
        · simp [hc]
        · exact (hv₁₁_not_Tu₀
            (by simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hv2)).elim
    rw [hinf0, finrank_bot, add_zero, finrank_span_singleton hv₁₁,
      hX.2.2.2.2.2.1 _ ((Projectivization.mem_affineCone_iff_mk_mem hu₀).mp hu₀C)] at hs
    exact hs
  obtain ⟨f₁, f₂, hNdet_u₀⟩ := exists_submatrix_det_ne_zero_of_rank_eq hN_rk4
  let N_x : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun a b ↦ match f₁ a with
      | none => C (v₁₁ (f₂ b))
      | some s => w₀ s (f₂ b)
  have hNx_eval : ∀ x : Fin 6 → K, eval x N_x.det = ((N_mat x).submatrix f₁ f₂).det := by
    intro x; rw [RingHom.map_det]; congr 1; ext a b; cases h : f₁ a <;> simp [N_x, N_mat, h]
  have hNx_notI : N_x.det ∉ I := fun hm ↦ hNdet_u₀ <| (hNx_eval u₀).symm.trans <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm u₀ hu₀C
  let M_x : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun a b ↦ match e₁ a with
      | Sum.inl s => w₀ s (e₂ b)
      | Sum.inr s => C (eval v₁₁ (w₁ s (e₂ b)))
  have hMx_eval : ∀ x : Fin 6 → K, eval x M_x.det = ((M_pair x v₁₁).submatrix e₁ e₂).det := by
    intro x; rw [RingHom.map_det]; congr 1; ext a b; cases h : e₁ a <;> simp [M_x, M_pair, h]
  have hMx_notI : M_x.det ∉ I := fun hm ↦ hv₁₁_det <| (hMx_eval u₀).symm.trans <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm u₀ hu₀C
  have hΔ₀_notI : Δ₀ ∉ I := fun hm ↦ hΔ₀_u₀ <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm u₀ hu₀C
  obtain ⟨ℓ₁, L₁, hT₁_ker, hevL₁, hL₁_notI⟩ :=
    exists_linearForm_notMem_vanishingIdeal_of_finrank_lt hX.2.2.2.1
      (W := Projectivization.affineTangentSpace X (Projectivization.mk K v₁₁ hv₁₁))
      (by
        rw [hX.2.2.2.2.2.1 _ ((Projectivization.mem_affineCone_iff_mk_mem hv₁₁).mp hv₁₁C)]
        omega)
  have hprod₀ : h * Δ₀ * M_x.det * N_x.det * L₁ ∉ I := fun hm ↦ by
    rcases hX.2.2.1.mem_or_mem hm with h1234 | h5
    · rcases hX.2.2.1.mem_or_mem h1234 with h123 | h4
      · rcases hX.2.2.1.mem_or_mem h123 with h12 | h3
        · exact (hX.2.2.1.mem_or_mem h12).elim hh hΔ₀_notI
        · exact hMx_notI h3
      · exact hNx_notI h4
    · exact hL₁_notI h5
  obtain ⟨v₀₀, hv₀₀C, hv₀₀, hprod₀_ev⟩ := exists_cone_ne_zero_eval_ne_zero hX hprod₀
  simp only [map_mul] at hprod₀_ev
  have hv₀₀_h : eval v₀₀ h ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hprod₀_ev)))
  have hv₀₀_Δ₀ : eval v₀₀ Δ₀ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hprod₀_ev)))
  have hv₀₀_Mdet : ((M_pair v₀₀ v₁₁).submatrix e₁ e₂).det ≠ 0 := by
    rw [← hMx_eval]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod₀_ev))
  have hv₀₀_Ndet : ((N_mat v₀₀).submatrix f₁ f₂).det ≠ 0 := by
    rw [← hNx_eval]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hprod₀_ev)
  have hv₀₀_L₁ : eval v₀₀ L₁ ≠ 0 := right_ne_zero_of_mul hprod₀_ev
  have hv₀₀_not_Tv₁₁ :
      v₀₀ ∉ Projectivization.affineTangentSpace X (Projectivization.mk K v₁₁ hv₁₁) :=
    fun hm ↦ hv₀₀_L₁ ((hevL₁ v₀₀).trans (hT₁_ker hm))
  have hsup_eq5 : Module.finrank K
      ↥(Projectivization.affineTangentSpace X (Projectivization.mk K v₀₀ hv₀₀) ⊔
        Projectivization.affineTangentSpace X (Projectivization.mk K v₁₁ hv₁₁)) = 5 := by
    have hge5 : 5 ≤ (M_pair v₀₀ v₁₁).rank := rank_ge_of_submatrix_det_ne_zero hv₀₀_Mdet
    rw [hrow_pair v₀₀ v₁₁ hv₀₀ hv₁₁ hv₀₀C hv₁₁C hv₀₀_Δ₀ hv₁₁_Δ₁] at hge5
    have hle5 := hX.2.2.2.2.2.2 _ ((Projectivization.mem_affineCone_iff_mk_mem hv₀₀).mp hv₀₀C)
      _ ((Projectivization.mem_affineCone_iff_mk_mem hv₁₁).mp hv₁₁C)
    omega
  have hv₁₁_not_Tv₀₀ :
      v₁₁ ∉ Projectivization.affineTangentSpace X (Projectivization.mk K v₀₀ hv₀₀) :=
    fun hm ↦ by
      have hge4 : 4 ≤ (N_mat v₀₀).rank := rank_ge_of_submatrix_det_ne_zero hv₀₀_Ndet
      rw [Matrix.rank_eq_finrank_span_row] at hge4
      have hle_T : Submodule.span K (Set.range (N_mat v₀₀).row) ≤
          Projectivization.affineTangentSpace X (Projectivization.mk K v₀₀ hv₀₀) := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨(_ | s), rfl⟩
        · exact hm
        · rw [hw₀_span v₀₀ hv₀₀C hv₀₀_Δ₀ hv₀₀]; exact Submodule.subset_span ⟨s, rfl⟩
      have hle3 := (Submodule.finrank_mono hle_T).trans
        (hX.2.2.2.2.2.1 _ ((Projectivization.mem_affineCone_iff_mk_mem hv₀₀).mp hv₀₀C)).le
      omega
  exact ⟨v₀₀, v₁₁, hv₀₀, hv₁₁, hv₀₀C, hv₁₁C, hv₀₀_h, hv₁₁_h, hsup_eq5, hv₀₀_not_Tv₁₁,
    hv₁₁_not_Tv₀₀⟩

end UniversalApexAndPair

section TangentialProjectionAndNormalization

/-- Linear polynomial pullback `K[W_0, W_1, W_2] →ₐ[K] K[Z_0, ..., Z_5]` induced by a linear map
$\pi : K^6 \to K^3$. -/
noncomputable def linearPullbackAlgHom {K : Type*} [Field K]
    (π : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 6) K :=
  linearMapPullback π

/-- Evaluation identity for `linearPullbackAlgHom`: `(linearPullbackAlgHom π F)(v) = F(π v)`. -/
@[simp]
theorem eval_linearPullbackAlgHom {K : Type*} [Field K]
    (π : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) (v : Fin 6 → K) :
    eval v (linearPullbackAlgHom π F) = eval (π v) F :=
  eval_linearMapPullback π F v

private lemma isHomogeneous_linearPullbackAlgHom {K : Type*} [Field K]
    (π : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) {d : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) : (linearPullbackAlgHom π F).IsHomogeneous d := by
  have hlin : ∀ a : Fin 3,
      (∑ i : Fin 6, C (π (Pi.single i 1) a) * MvPolynomial.X i).IsHomogeneous 1 := fun a ↦ by
    change ∑ i : Fin 6, _ ∈ homogeneousSubmodule (Fin 6) K 1
    exact Submodule.sum_mem _ fun i _ ↦ (isHomogeneous_X K i).C_mul _
  rw [F.as_sum, map_sum]
  change ∑ m ∈ F.support, _ ∈ homogeneousSubmodule (Fin 6) K d
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hm_deg : (∑ a : Fin 3, m a) = d := by
    have hd := hF (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hd
    simpa using hd
  dsimp only [linearPullbackAlgHom, linearMapPullback]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : (∏ a : Fin 3,
      (∑ i : Fin 6, C (π (Pi.single i 1) a) * MvPolynomial.X i) ^ m a).IsHomogeneous
      (∑ a : Fin 3, m a) := by
    have hstep : ∀ s : Finset (Fin 3),
        (∏ a ∈ s,
          (∑ i : Fin 6, C (π (Pi.single i 1) a) * MvPolynomial.X i) ^ m a).IsHomogeneous
          (∑ a ∈ s, m a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin 6) K
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat]
        have hapow := (hlin a).pow (m a)
        rw [one_mul] at hapow
        exact hapow.mul ih
    exact hstep Finset.univ
  rw [hm_deg] at hprod
  exact hprod.C_mul _

private lemma exists_mem_multiset_isPrime {R : Type*} [CommRing R] {P : Ideal R}
    (hP : P.IsPrime) (s : Multiset R) (hs : s.prod ∈ P) : ∃ g ∈ s, g ∈ P := by
  induction s using Multiset.induction_on with
  | empty => exact (hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hs isUnit_one)).elim
  | cons a t ih =>
    rw [Multiset.prod_cons] at hs
    rcases hP.mem_or_mem hs with ha | ht
    · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
    · obtain ⟨g, hgt, hgP⟩ := ih ht; exact ⟨g, Multiset.mem_cons_of_mem hgt, hgP⟩

/-- **Tangential Projection Curve Equation**: for any point $p \in X$ on a `IsClosedSeveriSurface`
in characteristic zero and any surjective linear projection $\pi_p : K^6 \to K^3$ with
$\ker \pi_p = \widehat{T}_p X$, there exists an irreducible homogeneous polynomial
$G \in K[W_0, W_1, W_2]$ of degree $d \ge 2$ whose pullback `linearPullbackAlgHom π_p G` belongs
to $I(\widehat{X})$. -/
theorem exists_tangential_projection_poly {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {p : ℙ K (Fin 6 → K)} (hp : p ∈ X)
    {π_p : (Fin 6 → K) →ₗ[K] (Fin 3 → K)} (hsurj : Function.Surjective π_p)
    (hker : LinearMap.ker π_p = Projectivization.affineTangentSpace X p) :
    ∃ (d : ℕ) (G : MvPolynomial (Fin 3) K),
      2 ≤ d ∧ G.IsHomogeneous d ∧ Irreducible G ∧
      linearPullbackAlgHom π_p G ∈
        MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  classical
  let cone := Projectivization.affineCone X
  let I := MvPolynomial.vanishingIdeal K cone
  let φ := linearPullbackAlgHom π_p
  have hexF : ∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ φ F ∈ I := by
    by_contra hno
    push Not at hno
    let A := MvPolynomial (Fin 6) K ⧸ I
    let L := FractionRing A
    have : I.IsPrime := hX.2.2.1
    have : Algebra.FiniteType K A :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
    let κ : MvPolynomial (Fin 6) K →ₐ[K] L :=
      (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K I)
    have hker_κ : ∀ f : MvPolynomial (Fin 6) K, κ f = 0 ↔ f ∈ I := fun f ↦ by
      change algebraMap A L (Ideal.Quotient.mk I f) = 0 ↔ f ∈ I
      rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
    let yA : Fin 3 → A := fun a ↦ Ideal.Quotient.mkₐ K I (φ (MvPolynomial.X a))
    let y : Fin 3 → L := fun a ↦ algebraMap A L (yA a)
    have hyA_ind : AlgebraicIndependent K yA :=
      algebraicIndependent_iff.mpr fun F hF ↦ by
        have hcomp_hom : aeval yA = (Ideal.Quotient.mkₐ K I).comp φ :=
          MvPolynomial.algHom_ext fun a ↦ by simp [yA]
        have hcomp : aeval yA F = Ideal.Quotient.mk I (φ F) :=
          AlgHom.congr_fun hcomp_hom F
        rw [hcomp, Ideal.Quotient.eq_zero_iff_mem] at hF
        by_contra hF0
        exact hno F hF0 hF
    have hy_ind : AlgebraicIndependent K y :=
      hyA_ind.map' (f := IsScalarTower.toAlgHom K A L) (IsFractionRing.injective A L)
    let E : IntermediateField K L := IntermediateField.adjoin K (Set.range y)
    have htrA : (Algebra.trdeg K A).toNat = 3 := by
      have h1 := Projectivization.ringKrullDim_quotient_vanishingIdeal_affineCone X
      rw [hX.2.2.2.2.1, TauCeti.ringKrullDim_eq_toNat_trdeg K A] at h1
      exact_mod_cast h1
    have halgE : ∀ i : Fin 6, IsIntegral E (κ (MvPolynomial.X i)) := fun i ↦ by
      let z : Fin 4 → A := Fin.cons (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)) yA
      have hnot_ind : ¬ AlgebraicIndependent K z := fun hz ↦ by
        have hle := Cardinal.toNat_le_toNat
          (by simpa using hz.lift_cardinalMk_le_trdeg : (4 : Cardinal) ≤ Algebra.trdeg K A)
          (trdeg_lt_aleph0_of_finiteType (R := K) (S := A))
        simp only [Cardinal.toNat_ofNat, htrA] at hle; omega
      rw [algebraicIndependent_iff] at hnot_ind; push Not at hnot_ind
      obtain ⟨P, hPev, hP0⟩ := hnot_ind
      let Q : Polynomial (MvPolynomial (Fin 3) K) := MvPolynomial.finSuccEquiv K 3 P
      have hQ0 : Q ≠ 0 := fun h0 ↦
        hP0 ((MvPolynomial.finSuccEquiv K 3).injective (by simp [Q, h0]))
      let ψE : MvPolynomial (Fin 3) K →ₐ[K] E :=
        aeval fun a : Fin 3 ↦ (⟨y a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ : E)
      have hψE_val : E.val.comp ψE = aeval y :=
        MvPolynomial.algHom_ext fun a ↦ by simp [ψE]
      have hψE_inj : Injective ψE := fun p₁ p₂ hp ↦
        hy_ind (by simpa [← AlgHom.comp_apply, hψE_val] using congrArg E.val hp)
      refine isAlgebraic_iff_isIntegral.mp ⟨Q.map ψE.toRingHom,
        fun hz0 ↦ hQ0 (Polynomial.map_injective _ hψE_inj (by rw [hz0, Polynomial.map_zero])),
        ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hhom_eq : (algebraMap E L).comp ψE.toRingHom =
          (algebraMap A L).comp (aeval yA).toRingHom := by
        change (E.val.comp ψE).toRingHom =
          ((IsScalarTower.toAlgHom K A L).comp (aeval yA)).toRingHom
        congr 1; exact hψE_val.trans (MvPolynomial.algHom_ext fun a ↦ by simp [y])
      rw [hhom_eq]
      change Polynomial.eval₂ ((algebraMap A L).comp (aeval yA).toRingHom)
        ((algebraMap A L) (z 0)) Q = 0
      rw [← Polynomial.hom_eval₂]
      have hevQ : ∀ R : MvPolynomial (Fin 4) K,
          Polynomial.eval₂ (aeval yA).toRingHom (z 0) (MvPolynomial.finSuccEquiv K 3 R) =
            aeval z R := fun R ↦ by
        induction R using MvPolynomial.induction_on with
        | C c =>
          change Polynomial.eval₂ (aeval yA).toRingHom (z 0)
            ((MvPolynomial.finSuccEquiv K 3) (algebraMap K (MvPolynomial (Fin 4) K) c)) = _
          rw [(MvPolynomial.finSuccEquiv K 3).commutes c,
            IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K),
            Polynomial.algebraMap_apply, Polynomial.eval₂_C]
          simp [MvPolynomial.algebraMap_eq]
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.eval₂_add, map_add, ih₁, ih₂]
        | mul_X p₁ j ih =>
          rw [map_mul, Polynomial.eval₂_mul, map_mul, ih, aeval_X]
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_X]
          · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C]
            simp [z]
      rw [hevQ P, hPev, map_zero]
    have : FiniteDimensional E L := by
      let TopF : IntermediateField E L :=
        IntermediateField.adjoin E (Set.range fun i : Fin 6 ↦ κ (MvPolynomial.X i))
      have : FiniteDimensional E TopF :=
        IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ ↦ hi ▸ halgE i
      have htop : TopF = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
        have hmemA : ∀ u : A, algebraMap A L u ∈ TopF := fun u ↦ by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
          induction f using MvPolynomial.induction_on with
          | C c =>
            change algebraMap A L (algebraMap K A c) ∈ TopF
            rw [← IsScalarTower.algebraMap_apply K A L, IsScalarTower.algebraMap_apply K E L]
            exact TopF.algebraMap_mem _
          | add _ _ ih₁ ih₂ => simpa [map_add] using TopF.add_mem ih₁ ih₂
          | mul_X g i ih =>
            rw [map_mul, map_mul]
            exact TopF.mul_mem ih (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
        exact TopF.div_mem (hmemA a) (hmemA b)
      exact Module.Finite.equiv
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
    choose D hDK hDy using fun a : Fin 3 ↦
      Derivation.exists_extension_fractionRing_of_algebraicIndependent y hy_ind a
    let frac (ai : Fin 3 × Fin 6) :=
      (IsLocalization.surj (nonZeroDivisors A) (D ai.1 (κ (MvPolynomial.X ai.2)))).choose
    have hfrac : ∀ ai : Fin 3 × Fin 6,
        D ai.1 (κ (MvPolynomial.X ai.2)) * algebraMap A L (frac ai).2 =
          algebraMap A L (frac ai).1 :=
      fun ai ↦ (IsLocalization.surj (nonZeroDivisors A)
        (D ai.1 (κ (MvPolynomial.X ai.2)))).choose_spec
    choose numP hnumP using fun ai : Fin 3 × Fin 6 ↦ Ideal.Quotient.mk_surjective (frac ai).1
    choose denP hdenP using fun ai : Fin 3 × Fin 6 ↦ Ideal.Quotient.mk_surjective (frac ai).2.1
    have hden_notI : ∀ ai : Fin 3 × Fin 6, denP ai ∉ I := fun ai hm ↦ by
      have h0 : ((frac ai).2 : A) = 0 := by
        rw [← hdenP ai, Ideal.Quotient.eq_zero_iff_mem]; exact hm
      exact nonZeroDivisors.ne_zero (frac ai).2.2 h0
    let δ : MvPolynomial (Fin 6) K := ∏ ai : Fin 3 × Fin 6, denP ai
    have hδ_notI : δ ∉ I := fun hm ↦ by
      obtain ⟨ai, -, hai⟩ := hX.2.2.1.prod_mem_iff.mp hm; exact hden_notI ai hai
    let W_poly (a : Fin 3) (i : Fin 6) : MvPolynomial (Fin 6) K :=
      numP (a, i) * ∏ ai ∈ Finset.univ.erase (a, i), denP ai
    have hW_κ : ∀ (a : Fin 3) (i : Fin 6),
        κ (W_poly a i) = κ δ * D a (κ (MvPolynomial.X i)) := fun a i ↦ by
      have hmul : κ (denP (a, i)) * ∏ ai ∈ Finset.univ.erase (a, i), κ (denP ai) = κ δ := by
        rw [Finset.mul_prod_erase Finset.univ (fun ai : Fin 3 × Fin 6 ↦ κ (denP ai))
          (Finset.mem_univ (a, i)), ← map_prod]
      have hnum_eq : κ (numP (a, i)) = algebraMap A L (frac (a, i)).1 := by
        change algebraMap A L (Ideal.Quotient.mk I (numP (a, i))) = _; rw [hnumP]
      have hden_eq : κ (denP (a, i)) = algebraMap A L (frac (a, i)).2 := by
        change algebraMap A L (Ideal.Quotient.mk I (denP (a, i))) = _; rw [hdenP]
      rw [show W_poly a i = numP (a, i) * ∏ ai ∈ Finset.univ.erase (a, i), denP ai from rfl,
        map_mul, map_prod, ← hmul, hnum_eq, ← hfrac (a, i), ← hden_eq]
      ring
    have hW_tan : ∀ f ∈ I, ∀ a : Fin 3, (∑ i : Fin 6, pderiv i f * W_poly a i) ∈ I :=
      fun f hf a ↦ by
        rw [← hker_κ, map_sum]
        have hsum : ∑ i : Fin 6, κ (pderiv i f * W_poly a i) =
            κ δ * ∑ i : Fin 6, κ (pderiv i f) * D a (κ (MvPolynomial.X i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hW_κ]; ring
        rw [hsum, ← MvPolynomial.deriv_chainRule κ (D a) (hDK a) f, (hker_κ f).mpr hf,
          map_zero, mul_zero]
    have hW_proj : ∀ a b : Fin 3,
        (∑ i : Fin 6, C (π_p (Pi.single i 1) b) * W_poly a i) -
          (if b = a then δ else 0) ∈ I := fun a b ↦ by
      rw [← hker_κ, map_sub, map_sum]
      have h1 : ∑ i : Fin 6, κ (C (π_p (Pi.single i 1) b) * W_poly a i) =
          κ δ * D a (y b) := by
        have hyb_eq : y b = κ (φ (MvPolynomial.X b)) := rfl
        have hpderiv_φ : ∀ i : Fin 6,
            pderiv i (φ (MvPolynomial.X b)) = C (π_p (Pi.single i 1) b) := fun i ↦ by
          dsimp only [φ, linearPullbackAlgHom, linearMapPullback]
          rw [aeval_X, map_sum]
          simp [pderiv_X, Pi.single_apply]
        rw [hyb_eq, MvPolynomial.deriv_chainRule κ (D a) (hDK a) (φ (MvPolynomial.X b)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpderiv_φ i, map_mul, hW_κ]
        ring
      rw [h1, hDy a b]
      by_cases hba : b = a <;> simp [hba]
    obtain ⟨q, hqC, hq0, hqδ⟩ := exists_cone_ne_zero_eval_ne_zero hX hδ_notI
    let pq := Projectivization.mk K q hq0
    have hpqX : pq ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hq0).mp hqC
    let Tq := Projectivization.affineTangentSpace X pq
    let u (a : Fin 3) : Fin 6 → K := fun i ↦ (eval q δ)⁻¹ * eval q (W_poly a i)
    have hu_mem : ∀ a : Fin 3, u a ∈ Tq := fun a ↦ by
      dsimp only [Tq, pq]
      rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hq0 rfl,
        MvPolynomial.mem_zariskiTangentSubspace_iff]
      ext ⟨f, hf⟩
      have hvan : eval q (∑ i : Fin 6, pderiv i f * W_poly a i) = 0 := by
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp (hW_tan f hf a) q hqC
      simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply, u]
      have hpull : (∑ i : Fin 6, eval q (pderiv i f) * ((eval q δ)⁻¹ * eval q (W_poly a i))) =
          (eval q δ)⁻¹ * eval q (∑ i : Fin 6, pderiv i f * W_poly a i) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul (eval q) (pderiv i f) (W_poly a i)]; ring
      rw [hpull, hvan, mul_zero]
    have hu_π : ∀ a : Fin 3, π_p (u a) = Pi.single a 1 := fun a ↦ by
      ext b
      have hvan : eval q ((∑ i : Fin 6, C (π_p (Pi.single i 1) b) * W_poly a i) -
          (if b = a then δ else 0)) = 0 := by
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp (hW_proj a b) q hqC
      have hπu : π_p (u a) b = (eval q δ)⁻¹ *
          eval q (∑ i : Fin 6, C (π_p (Pi.single i 1) b) * W_poly a i) := by
        conv_lhs => rw [show u a = ∑ i : Fin 6, u a i • Pi.single i (1 : K) by
          ext i; simp [Pi.single_apply]]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul (eval q) (C (π_p (Pi.single i 1) b)) (W_poly a i), eval_C]; ring
      rw [map_sub, sub_eq_zero] at hvan
      rw [hπu, hvan, Pi.single_apply]
      by_cases hba : b = a <;> simp [hba, inv_mul_cancel₀ hqδ]
    have hsurj_Tq : LinearMap.range (π_p.domRestrict Tq) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      refine ⟨∑ a : Fin 3, w a • ⟨u a, hu_mem a⟩, ?_⟩
      ext b
      simp [map_sum, hu_π, Finset.sum_apply, Pi.single_apply]
    have hrn := LinearMap.finrank_range_add_finrank_ker (π_p.domRestrict Tq)
    have hker_iso : LinearMap.ker (π_p.domRestrict Tq) ≃ₗ[K] ↥(Tq ⊓ LinearMap.ker π_p) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [hsurj_Tq, finrank_top, Module.finrank_fin_fun, hker_iso.finrank_eq, hker,
      hX.2.2.2.2.2.1 pq hpqX] at hrn
    dsimp only [Tq] at hrn
    have hge1 := one_le_finrank_inf_affineTangentSpace hX hpqX hp
    omega
  obtain ⟨F, hF0, hφF⟩ := hexF
  have hex_hom : ∃ d : ℕ, MvPolynomial.homogeneousComponent d F ≠ 0 ∧
      φ (MvPolynomial.homogeneousComponent d F) ∈ I := by
    have hne : ∃ d ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.homogeneousComponent d F ≠ 0 := by
      by_contra hall0; push Not at hall0
      exact hF0 ((MvPolynomial.sum_homogeneousComponent F).symm.trans
        (Finset.sum_eq_zero hall0))
    obtain ⟨d, hd_mem, hd_ne⟩ := hne
    refine ⟨d, hd_ne, MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ ?_⟩
    rw [aeval_eq_eval]
    let P : Polynomial K := ∑ k ∈ Finset.range (F.totalDegree + 1),
      Polynomial.monomial k (eval v (φ (MvPolynomial.homogeneousComponent k F)))
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
      Set.infinite_univ.mono fun t _ ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, show P.eval t = eval (t • v) (φ F) by
          conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent F, map_sum, map_sum]
          rw [show P.eval t = Polynomial.evalRingHom t P from rfl, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
            (isHomogeneous_linearPullbackAlgHom π_p
              (MvPolynomial.homogeneousComponent_isHomogeneous k F)).eval_smul, mul_comm]]
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hφF _
          (Projectivization.smul_mem_affineCone t hv)
    have hcoeff : P.coeff d = eval v (φ (MvPolynomial.homogeneousComponent d F)) := by
      rw [show P.coeff d = Polynomial.lcoeff K d P from rfl, map_sum, Finset.sum_eq_single d]
      · simp
      · intro b _ hbd
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, ite_eq_right hbd]
      · intro hnot; exact (hnot hd_mem).elim
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  obtain ⟨d, hFd0, hφFd⟩ := hex_hom
  set Fd := MvPolynomial.homogeneousComponent d F
  have hFd_hom : Fd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
  obtain ⟨s, hs_prime, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors Fd hFd0
  have hs_mem : s.prod ∈ Ideal.comap φ.toRingHom I := by
    have hmul : φ (s.prod * ↑u * ↑u⁻¹) ∈ I := by
      rw [hu, map_mul]; exact I.mul_mem_right _ hφFd
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmul
  obtain ⟨G, hGs, hφG⟩ := exists_mem_multiset_isPrime (hX.2.2.1.comap φ.toRingHom) s hs_mem
  have hG_irr : Irreducible G := (hs_prime G hGs).irreducible
  obtain ⟨q, hq⟩ := (Multiset.dvd_prod hGs).trans (hu ▸ dvd_mul_right _ _)
  have hG_hom : G.IsHomogeneous G.totalDegree :=
    (hq ▸ hFd_hom).of_mul_left (right_ne_zero_of_mul (hq ▸ hFd0 : G * q ≠ 0))
  have hG_deg1 : 1 ≤ G.totalDegree := by
    by_contra h0
    have hd0 : G.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
    have hc0 : G.coeff 0 ≠ 0 := fun hc ↦ hG_irr.ne_zero (by rw [hd0, hc, map_zero])
    exact hG_irr.not_isUnit (hd0 ▸ isUnit_iff_exists_inv.mpr
      ⟨C (G.coeff 0)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
  have hG_deg2 : 2 ≤ G.totalDegree := by
    by_contra hlt2
    have hd1 : G.totalDegree = 1 := by omega
    have hG1 : G.IsHomogeneous 1 := hd1 ▸ hG_hom
    have hφG1 : (φ G).IsHomogeneous 1 := isHomogeneous_linearPullbackAlgHom π_p hG1
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin 3 → K, eval w₀ G ≠ 0 := by
      by_contra hall0; push Not at hall0
      exact hG_irr.ne_zero (MvPolynomial.funext fun w ↦ by simpa using hall0 w)
    obtain ⟨v₀, rfl⟩ := hsurj w₀
    have hv₀_φG : eval v₀ (φ G) ≠ 0 := by rwa [eval_linearPullbackAlgHom]
    have hlin_form : ∀ v : Fin 6 → K,
        eval v (φ G) = ∑ i : Fin 6, (φ G).coeff (Finsupp.single i 1) * v i := fun v ↦ by
      conv_lhs => rw [(φ G).as_sum, map_sum]
      have hsupp : ∀ m ∈ (φ G).support, ∃ i : Fin 6, m = Finsupp.single i 1 := fun m hm ↦ by
        have hdeg := hφG1 (mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hdeg
        have hsum1 : ∑ i : Fin 6, m i = 1 := by simpa using hdeg
        obtain ⟨i, -, hi_ne⟩ : ∃ i ∈ Finset.univ, m i ≠ 0 :=
          Finset.exists_ne_zero_of_sum_ne_zero (by omega)
        have hrest : ∀ j : Fin 6, j ≠ i → m j = 0 := fun j hji ↦ by
          have hs := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
          rw [hsum1] at hs
          have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hi_ne
          have hsum0 : ∑ x ∈ Finset.univ.erase i, m x = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp hsum0) j
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hmi1 : m i = 1 := by
          have hs := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
          rw [Finset.sum_eq_zero fun j hj ↦ hrest j (Finset.mem_erase.mp hj).1, add_zero] at hs
          exact hs.trans hsum1
        exact ⟨i, Finsupp.ext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [hmi1]
          · simp [hji, hrest j hji]⟩
      let injS : Fin 6 ↪ (Fin 6 →₀ ℕ) :=
        ⟨fun i ↦ Finsupp.single i 1, fun i j h ↦ by
          by_contra hij
          have := Finsupp.ext_iff.mp h i
          simp [hij] at this⟩
      have hsub : (φ G).support ⊆ Finset.univ.map injS := fun m hm ↦ by
        obtain ⟨i, rfl⟩ := hsupp m hm
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [Finset.sum_subset hsub (fun m _ hm ↦ by
        rw [notMem_support_iff.mp hm, monomial_zero, map_zero]), Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_monomial]
      change (φ G).coeff (Finsupp.single i 1) *
          ((Finsupp.single i 1).prod fun n e ↦ v n ^ e) =
        (φ G).coeff (Finsupp.single i 1) * v i
      rw [Finsupp.prod_single_index (by simp), pow_one]
    let ℓG : (Fin 6 → K) →ₗ[K] K :=
      { toFun := fun v ↦ ∑ i : Fin 6, (φ G).coeff (Finsupp.single i 1) * v i
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
    have hspan_le : Submodule.span K cone ≤ LinearMap.ker ℓG :=
      Submodule.span_le.mpr fun v hv ↦ LinearMap.mem_ker.mpr <| by
        change ∑ i : Fin 6, (φ G).coeff (Finsupp.single i 1) * v i = 0
        rw [← hlin_form v]
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hφG v hv
    rw [span_affineCone_eq_top_of_isNondegenerate hX.2.2.2.1] at hspan_le
    exact hv₀_φG ((hlin_form v₀).trans (hspan_le Submodule.mem_top))
  exact ⟨G.totalDegree, G, hG_deg2, hG_hom, hG_irr, hφG⟩

/-- **Smooth Coordinate Normalization**: given $v_0 \in \widehat{X} \setminus \{0\}$ on a
`IsClosedSeveriSurface`, there exists a linear equivalence $e : K^6 \simeq_K K^6$ sending
$e_0 \mapsto v_0$ and mapping $\mathrm{span}\{e_0, e_1, e_2\}$ onto $\widehat{T}_{[v_0]} X$, so
the pulled-back surface $X' = \mathbb{P}(e^{-1})(X)$ satisfies `IsClosedSeveriSurface K X'`, has
$e_0 \in \widehat{X'}$, and has $\widehat{T}_{[e_0]} X' = \{z \in K^6 : z_3 = z_4 = z_5 = 0\}$. -/
theorem exists_coord_normalization_at_point {K : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {v₀ : Fin 6 → K} (hv₀C : v₀ ∈ Projectivization.affineCone X) (hv₀ : v₀ ≠ 0) :
    ∃ e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K),
      e (Pi.single 0 1) = v₀ ∧
      (∀ z : Fin 6 → K,
        e z ∈ Projectivization.affineTangentSpace X (Projectivization.mk K v₀ hv₀) ↔
          z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0) ∧
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsClosedSeveriSurface K X' ∧
      Pi.single 0 (1 : K) ∈ Projectivization.affineCone X' ∧
      ∀ he0 : (Pi.single 0 (1 : K) : Fin 6 → K) ≠ 0,
        Projectivization.affineTangentSpace X' (Projectivization.mk K (Pi.single 0 1) he0) =
          {z : Fin 6 → K | z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0} := by
  let p₀ := Projectivization.mk K v₀ hv₀
  have hp₀X : p₀ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hv₀).mp hv₀C
  let T := Projectivization.affineTangentSpace X p₀
  have hT_dim : Module.finrank K T = 3 := hX.2.2.2.2.2.1 p₀ hp₀X
  have hv₀T : v₀ ∈ T := cone_mem_affineTangentSpace_mk hX.1 hv₀C hv₀
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (K ∙ v₀)
  let W₁ : Submodule K (Fin 6 → K) := T ⊓ C₀
  have hW₁_inf : (K ∙ v₀) ⊓ W₁ = ⊥ := eq_bot_iff.mpr fun x ⟨hx0, _, hxC⟩ ↦ by
    have hm : x ∈ (K ∙ v₀) ⊓ C₀ := ⟨hx0, hxC⟩
    rwa [hC₀.inf_eq_bot] at hm
  have hv₀_span_le : (K ∙ v₀) ≤ T := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hv₀T
  have hW₁_sup : (K ∙ v₀) ⊔ W₁ = T := le_antisymm
    (sup_le hv₀_span_le inf_le_left)
    (fun t ht ↦ by
      have htop : t ∈ (K ∙ v₀) ⊔ C₀ := hC₀.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨w₀, hw₀, c₀, hc₀, rfl⟩ := Submodule.mem_sup.mp htop
      have hw₀T : w₀ ∈ T := hv₀_span_le hw₀
      have hc₀T : c₀ ∈ T := by simpa using T.sub_mem ht hw₀T
      exact Submodule.mem_sup.mpr ⟨w₀, hw₀, c₀, ⟨hc₀T, hc₀⟩, rfl⟩)
  have hW₁_dim : Module.finrank K W₁ = 2 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v₀) W₁
    rw [hW₁_sup, hW₁_inf, finrank_bot, add_zero, finrank_span_singleton hv₀, hT_dim] at hs
    omega
  have : Module.Free K W₁ := Module.Free.of_divisionRing K W₁
  obtain ⟨b₁⟩ : Nonempty (Module.Basis (Fin 2) K W₁) := ⟨Module.finBasisOfFinrankEq K W₁ hW₁_dim⟩
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl T
  have hW₂_dim : Module.finrank K W₂ = 3 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq T W₂
    rw [hW₂.sup_eq_top, hW₂.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hT_dim] at hs
    omega
  have : Module.Free K W₂ := Module.Free.of_divisionRing K W₂
  obtain ⟨b₂⟩ : Nonempty (Module.Basis (Fin 3) K W₂) := ⟨Module.finBasisOfFinrankEq K W₂ hW₂_dim⟩
  let vecs : Fin 6 → (Fin 6 → K) :=
    ![v₀, (b₁ 0).1, (b₁ 1).1, (b₂ 0).1, (b₂ 1).1, (b₂ 2).1]
  have hli : LinearIndependent K vecs := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_six] at hc
    let t_part : Fin 6 → K := c 0 • vecs 0 + c 1 • vecs 1 + c 2 • vecs 2
    let n_part : Fin 6 → K := c 3 • vecs 3 + c 4 • vecs 4 + c 5 • vecs 5
    have ht_mem : t_part ∈ T := Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hv₀T) (Submodule.smul_mem _ _ (b₁ 0).2.1))
      (Submodule.smul_mem _ _ (b₁ 1).2.1)
    have hn_mem : n_part ∈ W₂ := Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (b₂ 0).2) (Submodule.smul_mem _ _ (b₂ 1).2))
      (Submodule.smul_mem _ _ (b₂ 2).2)
    have hsum_tn : t_part + n_part = 0 := by
      dsimp only [t_part, n_part]; rw [← hc]; abel
    have hn_zero : n_part = 0 := by
      have hm : n_part ∈ T ⊓ W₂ := by
        refine ⟨?_, hn_mem⟩
        rw [eq_neg_of_add_eq_zero_right hsum_tn]; exact T.neg_mem ht_mem
      rwa [hW₂.inf_eq_bot, Submodule.mem_bot] at hm
    have ht_zero : t_part = 0 := by rwa [hn_zero, add_zero] at hsum_tn
    have hc345 : c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 := by
      have hb₂_sum : ∑ j : Fin 3, ![c 3, c 4, c 5] j • b₂ j = 0 := Subtype.ext <| by
        rw [Fin.sum_univ_three]; simpa [n_part, vecs] using hn_zero
      have h0 := Fintype.linearIndependent_iff.mp b₂.linearIndependent ![c 3, c 4, c 5] hb₂_sum
      exact ⟨h0 0, h0 1, h0 2⟩
    let w₁_part : Fin 6 → K := c 1 • (b₁ 0).1 + c 2 • (b₁ 1).1
    have hw₁_mem : w₁_part ∈ W₁ :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (b₁ 0).2) (Submodule.smul_mem _ _ (b₁ 1).2)
    have ht_sum : c 0 • v₀ + w₁_part = 0 := by
      simpa [t_part, w₁_part, vecs, add_assoc] using ht_zero
    have hw₁_zero : w₁_part = 0 := by
      have hm : w₁_part ∈ (K ∙ v₀) ⊓ W₁ := by
        refine ⟨?_, hw₁_mem⟩
        rw [eq_neg_of_add_eq_zero_right ht_sum]
        exact (K ∙ v₀).neg_mem (Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩)
      rwa [hW₁_inf, Submodule.mem_bot] at hm
    have hc0 : c 0 = 0 := by
      rw [hw₁_zero, add_zero] at ht_sum
      exact (smul_eq_zero.mp ht_sum).resolve_right hv₀
    have hc12 : c 1 = 0 ∧ c 2 = 0 := by
      have hb₁_sum : ∑ j : Fin 2, ![c 1, c 2] j • b₁ j = 0 := Subtype.ext <| by
        rw [Fin.sum_univ_two]; exact hw₁_zero
      have h0 := Fintype.linearIndependent_iff.mp b₁.linearIndependent ![c 1, c 2] hb₁_sum
      exact ⟨h0 0, h0 1⟩
    intro i; fin_cases i <;> simp [hc0, hc12, hc345]
  let f_lin : (Fin 6 → K) →ₗ[K] (Fin 6 → K) := Fintype.linearCombination K vecs
  have hf_inj : Function.Injective f_lin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [Submodule.mem_bot]
    exact funext (Fintype.linearIndependent_iff.mp hli c
      (by simpa [f_lin, Fintype.linearCombination_apply] using hc))
  let e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K) :=
    LinearEquiv.ofBijective f_lin ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
  have he_sum : ∀ z : Fin 6 → K, e z = ∑ i : Fin 6, z i • vecs i := fun z ↦ by
    change Fintype.linearCombination K vecs z = _
    rw [Fintype.linearCombination_apply]
  have he_single : ∀ i : Fin 6, e (Pi.single i 1) = vecs i := fun i ↦ by
    rw [he_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
    simp
  have he_zero : e (Pi.single 0 1) = v₀ := he_single 0
  have he_memT : ∀ z : Fin 6 → K, e z ∈ T ↔ z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := fun z ↦ by
    rw [he_sum z, Fin.sum_univ_six]
    have ht_part : z 0 • vecs 0 + z 1 • vecs 1 + z 2 • vecs 2 ∈ T :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀T)
        (Submodule.smul_mem _ _ (b₁ 0).2.1)) (Submodule.smul_mem _ _ (b₁ 1).2.1)
    constructor
    · intro hmem
      have hn_in_T : z 3 • vecs 3 + z 4 • vecs 4 + z 5 • vecs 5 ∈ T := by
        have hsub := T.sub_mem hmem ht_part
        convert hsub using 1; abel
      have hn_in_W₂ : z 3 • vecs 3 + z 4 • vecs 4 + z 5 • vecs 5 ∈ W₂ :=
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (b₂ 0).2)
          (Submodule.smul_mem _ _ (b₂ 1).2)) (Submodule.smul_mem _ _ (b₂ 2).2)
      have hn0 : z 3 • vecs 3 + z 4 • vecs 4 + z 5 • vecs 5 = 0 := by
        have hm : z 3 • vecs 3 + z 4 • vecs 4 + z 5 • vecs 5 ∈ T ⊓ W₂ := ⟨hn_in_T, hn_in_W₂⟩
        rwa [hW₂.inf_eq_bot, Submodule.mem_bot] at hm
      have hb₂_sum : ∑ j : Fin 3, ![z 3, z 4, z 5] j • b₂ j = 0 := Subtype.ext <| by
        rw [Fin.sum_univ_three]; simpa [vecs] using hn0
      have h0 := Fintype.linearIndependent_iff.mp b₂.linearIndependent ![z 3, z 4, z 5] hb₂_sum
      exact ⟨h0 0, h0 1, h0 2⟩
    · rintro ⟨hz3, hz4, hz5⟩
      simpa [hz3, hz4, hz5, add_assoc] using ht_part
  refine ⟨e, he_zero, he_memT, isClosedSeveriSurface_image_map_linearEquiv e.symm hX, ?_, ?_⟩
  · rw [Projectivization.affineCone_image_map_linearEquiv]
    exact ⟨v₀, hv₀C, by rw [← he_zero, e.symm_apply_apply]⟩
  · intro he0
    have hmk_eq : Projectivization.mk K (Pi.single 0 (1 : K)) he0 =
        Projectivization.map e.symm.toLinearMap e.symm.injective p₀ := by
      rw [Projectivization.map_mk]
      congr 1; exact (e.symm_apply_eq.mpr he_zero.symm).symm
    rw [hmk_eq, Projectivization.affineTangentSpace_image_map_linearEquiv]
    ext z
    constructor
    · rintro ⟨w, hwT, rfl⟩
      exact (he_memT (e.symm w)).mp (by simpa using hwT)
    · intro hz
      exact ⟨e z, (he_memT z).mpr hz, e.symm_apply_apply z⟩

end TangentialProjectionAndNormalization

end PaperLib.AlgebraicGeometry.ProjectiveSpace
