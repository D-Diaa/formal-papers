module

public import PaperLib.Analysis.MicrolocalRadialPropagation.ChartBracket

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Boundary.Basic

/-!
# Collar-Chart $\mathrm{b}$-Poisson Bracket on the $\mathrm{b}$-Cosphere Bundle

Constructs the collar-chart coordinates, $\mathrm{b}$-frame, covector lift, and collar-chart
$\mathrm{b}$-Poisson bracket `colBracket` smooth up to $\partial X$, and proves its exact
agreement with the interior symplectic bracket `intBracket` on $X^\circ = \{\rho > 0\}$.

## Main declarations

- `Microlocal.colChartSet`, `Microlocal.isOpen_colChartSet`: collar chart domain on $X$.
- `Microlocal.colBracket`, `Microlocal.contMDiffAt_colBracket`: collar-chart $\mathrm{b}$-Poisson
  bracket on `UnitTangentBundle n X`, smooth up to $\partial X$.
- `Microlocal.colBracket_eq_intBracket`: agreement of `colBracket` with `intBracket` on
  $X^\circ = \{\rho > 0\}$.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: boundary-smooth collar
  $\mathrm{b}$-Poisson bracket for `Microlocal.melrose_bCalculus_exists`.
-/

public section

open scoped ContDiff Manifold InnerProductSpace
open Set Filter Topology Bundle

noncomputable section

namespace Microlocal

universe u

/-! ### Section 1: Collar Chart Coordinates, Frame, and Covector Lift -/

section CollarCoords

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Half-space normal coordinate map `ℝ → normalIioOpens c.eps`, exact on `[0, c.eps)`. -/
private def normCoord (c : RhoCollar ρ) (t : ℝ) :
    TauCeti.EuclideanHalfSpace.normalIioOpens c.eps :=
  @dite _ (0 ≤ t ∧ t < c.eps) (Classical.propDecidable _)
    (fun ht ↦ ⟨⟨EuclideanSpace.single (0 : Fin 1) t, by simp [ht.1]⟩,
      by simpa using ht.2⟩)
    (fun _ ↦ ⟨⟨0, by simp⟩, by simpa using c.eps_pos⟩)

private lemma normCoord_val (c : RhoCollar ρ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < c.eps) :
    ((normCoord c t : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
      EuclideanHalfSpace 1).1 = EuclideanSpace.single (0 : Fin 1) t := by
  dsimp only [normCoord]
  rw [dite_eq_left ⟨ht0, ht1⟩]

private lemma normCoord_eq_of_snd (c : RhoCollar ρ)
    (w : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
    normCoord c ((w : EuclideanHalfSpace 1).1 0) = w := by
  have ht0 : 0 ≤ (w : EuclideanHalfSpace 1).1 0 := w.1.2
  have ht1 : (w : EuclideanHalfSpace 1).1 0 < c.eps :=
    TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp w.2
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [normCoord_val c ht0 ht1]

private def single0CLM (n : ℕ) : Euc n →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma single0CLM_apply (n : ℕ) (z : Euc n) :
    single0CLM n z = EuclideanSpace.single (0 : Fin 1) (z 0) := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [single0CLM]

private def bdryFrame (b₀ b : ↥((𝓡∂ (n + 1)).boundary X)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) b :=
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) b₀).symmL ℝ b

private def bdryFrameInv (b₀ b : ↥((𝓡∂ (n + 1)).boundary X)) :
    TangentSpace (𝓡 n) b →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) b₀).continuousLinearMapAt ℝ b

private lemma bdryFrameInv_comp_bdryFrame (b₀ b : ↥((𝓡∂ (n + 1)).boundary X))
    (hb : b ∈ (extChartAt (𝓡 n) b₀).source) (v : EuclideanSpace ℝ (Fin n)) :
    bdryFrameInv b₀ b (bdryFrame b₀ b v) = v := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hbase : b ∈
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) b₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hb
  exact (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    b₀).continuousLinearMapAt_symmL (R := ℝ) hbase v

private lemma bdryFrame_comp_bdryFrameInv (b₀ b : ↥((𝓡∂ (n + 1)).boundary X))
    (hb : b ∈ (extChartAt (𝓡 n) b₀).source) (v : TangentSpace (𝓡 n) b) :
    bdryFrame b₀ b (bdryFrameInv b₀ b v) = v := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hbase : b ∈
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) b₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hb
  exact (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    b₀).symmL_continuousLinearMapAt (R := ℝ) hbase v

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma isOpen_bdry_extChartAt_target (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) :
    IsOpen (extChartAt (𝓡 n) b₀).target := by
  rw [extChartAt_target]
  simpa using (chartAt (EuclideanSpace ℝ (Fin n)) b₀).open_target

private def colInvSub (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (z : Euc n) :
    c.collarOpens :=
  c.toDiffeomorph.symm
    ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2, normCoord c (z 0))

private def colInv (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (z : Euc n) : X :=
  (colInvSub c b₀ z).1

private def colFwd (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    (x : c.collarOpens) : Euc n :=
  (halfSpaceLinearEquiv n).symm
    (ρ x.1, extChartAt (𝓡 n) b₀ (c.toDiffeomorph x).1)

private def colDom (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) : Set (Euc n) :=
  {z : Euc n | z 0 < c.eps ∧ (halfSpaceLinearEquiv n z).2 ∈ (extChartAt (𝓡 n) b₀).target}

/-- Collar chart open neighborhood in $X$ determined by a boundary point `b₀`. -/
def colChartSet (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) : Set X :=
  {x : X | ∃ hx : x ∈ c.collarOpens,
    (c.toDiffeomorph ⟨x, hx⟩).1 ∈ (extChartAt (𝓡 n) b₀).source}

@[simp] lemma mem_colChartSet_iff (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (x : X) :
    x ∈ colChartSet c b₀ ↔
      ∃ hx : x ∈ c.collarOpens, (c.toDiffeomorph ⟨x, hx⟩).1 ∈ (extChartAt (𝓡 n) b₀).source :=
  Iff.rfl

private lemma isOpen_colDom (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) :
    IsOpen (colDom c b₀) := by
  change IsOpen ({z : Euc n | (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) z < c.eps} ∩
    (fun z : Euc n ↦ (halfSpaceLinearEquiv n z).2) ⁻¹' (extChartAt (𝓡 n) b₀).target)
  refine (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
    continuous_const).inter ?_
  exact (isOpen_bdry_extChartAt_target b₀).preimage
    (continuous_snd.comp (halfSpaceLinearEquiv n).continuous)

lemma isOpen_colChartSet (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) :
    IsOpen (colChartSet c b₀) := by
  have hopen_b : IsOpen (extChartAt (𝓡 n) b₀).source := by
    rw [extChartAt_source]
    exact (chartAt (EuclideanSpace ℝ (Fin n)) b₀).open_source
  have hpre : IsOpen
      {x : c.collarOpens | (c.toDiffeomorph x).1 ∈ (extChartAt (𝓡 n) b₀).source} :=
    hopen_b.preimage (continuous_fst.comp c.toDiffeomorph.continuous)
  rw [isOpen_induced_iff] at hpre
  rcases hpre with ⟨W, hW, hWeq⟩
  have hEq : colChartSet c b₀ = (c.collarOpens : Set X) ∩ W := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have hmem : (⟨x, hx⟩ : c.collarOpens) ∈ Subtype.val ⁻¹' W := by
        rw [hWeq]; exact hxb
      exact ⟨hx, hmem⟩
    · rintro ⟨hx, hxW⟩
      refine ⟨hx, ?_⟩
      have hmem : (⟨x, hx⟩ : c.collarOpens) ∈ Subtype.val ⁻¹' W := hxW
      rwa [hWeq] at hmem
  rw [hEq]
  exact c.collarOpens.isOpen.inter hW

private lemma colInvSub_colFwd (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {x : c.collarOpens} (hx : (c.toDiffeomorph x).1 ∈ (extChartAt (𝓡 n) b₀).source) :
    colInvSub c b₀ (colFwd c b₀ x) = x := by
  dsimp only [colInvSub, colFwd]
  have h0 : ((halfSpaceLinearEquiv n).symm
      (ρ x.1, extChartAt (𝓡 n) b₀ (c.toDiffeomorph x).1)) 0 = ρ x.1 := by simp
  have h2 : (halfSpaceLinearEquiv n
      ((halfSpaceLinearEquiv n).symm
        (ρ x.1, extChartAt (𝓡 n) b₀ (c.toDiffeomorph x).1))).2 =
      extChartAt (𝓡 n) b₀ (c.toDiffeomorph x).1 := by simp
  rw [h0, h2, (extChartAt (𝓡 n) b₀).left_inv hx, ← c.snd_eq_rho x, normCoord_eq_of_snd]
  exact c.toDiffeomorph.symm_apply_apply x

private lemma colFwd_colInvSub (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {z : Euc n} (hz0 : 0 ≤ z 0) (hz : z ∈ colDom c b₀) :
    colFwd c b₀ (colInvSub c b₀ z) = z := by
  dsimp only [colFwd, colInvSub]
  have hrho : ρ (c.toDiffeomorph.symm
      ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2,
        normCoord c (z 0))).1 = z 0 := by
    rw [← c.snd_eq_rho, c.toDiffeomorph.apply_symm_apply]
    simp [normCoord_val c hz0 hz.1]
  rw [hrho, c.toDiffeomorph.apply_symm_apply, (extChartAt (𝓡 n) b₀).right_inv hz.2]
  exact (halfSpaceLinearEquiv n).symm_apply_apply z

private def colFrame (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (z : Euc n) :
    Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) (colInv c b₀ z) :=
  (collarDerivInv c (colInvSub c b₀ z)).comp
    (((bdryFrame b₀ ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
        (halfSpaceLinearEquiv n : Euc n →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)))).prod
      (single0CLM n))

private def colFrameInv (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    (x : c.collarOpens) :
    TangentSpace (𝓡∂ (n + 1)) x.1 →L[ℝ] Euc n :=
  ((halfSpaceLinearEquiv n).symm : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] Euc n).comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) (c.toDiffeomorph x).1)
          (TangentSpace (𝓡∂ 1) (c.toDiffeomorph x).2))).prod
      ((bdryFrameInv b₀ (c.toDiffeomorph x).1).comp
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 n) (c.toDiffeomorph x).1)
          (TangentSpace (𝓡∂ 1) (c.toDiffeomorph x).2)))).comp
      (collarDeriv c x))

private lemma colFrameInv_comp_colFrame (c : RhoCollar ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) {z : Euc n} (hz : z ∈ colDom c b₀) (u : Euc n) :
    colFrameInv c b₀ (colInvSub c b₀ z) (colFrame c b₀ z u) = u := by
  have h1 : (c.toDiffeomorph (colInvSub c b₀ z)).1 =
      (extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2 := by
    dsimp only [colInvSub]
    rw [c.toDiffeomorph.apply_symm_apply]
  have hy_src : (c.toDiffeomorph (colInvSub c b₀ z)).1 ∈ (extChartAt (𝓡 n) b₀).source := by
    rw [h1]
    exact (extChartAt (𝓡 n) b₀).map_target hz.2
  let w : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph (colInvSub c b₀ z)) :=
    (bdryFrame b₀ ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2)
      (halfSpaceLinearEquiv n u).2, single0CLM n u)
  have hcd : collarDeriv c (colInvSub c b₀ z) (collarDerivInv c (colInvSub c b₀ z) w) = w :=
    congrArg (fun T : _ →L[ℝ] _ ↦ T w) (collarDeriv_comp_collarDerivInv c (colInvSub c b₀ z))
  change (halfSpaceLinearEquiv n).symm
      (((collarDeriv c (colInvSub c b₀ z) (collarDerivInv c (colInvSub c b₀ z) w)).2) 0,
        bdryFrameInv b₀ (c.toDiffeomorph (colInvSub c b₀ z)).1
          (collarDeriv c (colInvSub c b₀ z) (collarDerivInv c (colInvSub c b₀ z) w)).1) = u
  rw [hcd]
  have htr : bdryFrameInv b₀ (c.toDiffeomorph (colInvSub c b₀ z)).1
        (bdryFrame b₀ ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2)
          (halfSpaceLinearEquiv n u).2) = (halfSpaceLinearEquiv n u).2 := by
    rw [← h1]
    exact bdryFrameInv_comp_bdryFrame b₀ _ hy_src _
  change (halfSpaceLinearEquiv n).symm
      ((single0CLM n u) 0,
        bdryFrameInv b₀ (c.toDiffeomorph (colInvSub c b₀ z)).1
          (bdryFrame b₀ ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2)
            (halfSpaceLinearEquiv n u).2)) = u
  rw [htr, single0CLM_apply]
  simp only [PiLp.single_apply, ite_true]
  change (halfSpaceLinearEquiv n).symm
    ((halfSpaceLinearEquiv n u).1, (halfSpaceLinearEquiv n u).2) = u
  exact (halfSpaceLinearEquiv n).symm_apply_apply u

private lemma colFrame_comp_colFrameInv (c : RhoCollar ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) {z : Euc n} (hz : z ∈ colDom c b₀)
    (v : TangentSpace (𝓡∂ (n + 1)) (colInv c b₀ z)) :
    colFrame c b₀ z (colFrameInv c b₀ (colInvSub c b₀ z) v) = v := by
  have h1 : (c.toDiffeomorph (colInvSub c b₀ z)).1 =
      (extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2 := by
    dsimp only [colInvSub]
    rw [c.toDiffeomorph.apply_symm_apply]
  have hy_src : (c.toDiffeomorph (colInvSub c b₀ z)).1 ∈ (extChartAt (𝓡 n) b₀).source := by
    rw [h1]
    exact (extChartAt (𝓡 n) b₀).map_target hz.2
  have htr : bdryFrame b₀ ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2)
        (bdryFrameInv b₀ (c.toDiffeomorph (colInvSub c b₀ z)).1
          (collarDeriv c (colInvSub c b₀ z) v).1) =
      (collarDeriv c (colInvSub c b₀ z) v).1 := by
    rw [← h1]
    exact bdryFrame_comp_bdryFrameInv b₀ _ hy_src _
  have hsnd : single0CLM n (colFrameInv c b₀ (colInvSub c b₀ z) v) =
      (collarDeriv c (colInvSub c b₀ z) v).2 := by
    rw [single0CLM_apply]
    have h0 : colFrameInv c b₀ (colInvSub c b₀ z) v 0 =
        (collarDeriv c (colInvSub c b₀ z) v).2 0 := by
      change ((halfSpaceLinearEquiv n).symm
        (((collarDeriv c (colInvSub c b₀ z) v).2) 0, _)) 0 = _
      simp
    rw [h0]
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  have hfst : (halfSpaceLinearEquiv n (colFrameInv c b₀ (colInvSub c b₀ z) v)).2 =
      bdryFrameInv b₀ (c.toDiffeomorph (colInvSub c b₀ z)).1
        (collarDeriv c (colInvSub c b₀ z) v).1 := by
    change (halfSpaceLinearEquiv n ((halfSpaceLinearEquiv n).symm (_, _))).2 = _
    simp
    rfl
  change collarDerivInv c (colInvSub c b₀ z)
      (bdryFrame b₀ ((extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n z).2)
          (halfSpaceLinearEquiv n (colFrameInv c b₀ (colInvSub c b₀ z) v)).2,
        single0CLM n (colFrameInv c b₀ (colInvSub c b₀ z) v)) = v
  rw [hfst, htr, hsnd]
  exact ContinuousLinearMap.ext_iff.mp
    (collarDerivInv_comp_collarDeriv c (colInvSub c b₀ z)) v

private lemma colFrame_injective (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {z : Euc n} (hz : z ∈ colDom c b₀) :
    Function.Injective (colFrame c b₀ z) := fun u₁ u₂ hu ↦ by
  have := congrArg (colFrameInv c b₀ (colInvSub c b₀ z)) hu
  rwa [colFrameInv_comp_colFrame c b₀ hz, colFrameInv_comp_colFrame c b₀ hz] at this

private lemma colFrameInv_bMap (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {x : c.collarOpens} (v : TangentSpace (𝓡∂ (n + 1)) x.1) :
    colFrameInv c b₀ x (bMap c x.1 v) =
      (collarFreqScale (collarLam c) (colFwd c b₀ x, colFrameInv c b₀ x v)).2 := by
  have hb : collarDeriv c x (bMap c x.1 v) =
      ((collarDeriv c x v).1, collarLam c (ρ x.1) • (collarDeriv c x v).2) := by
    change collarDeriv c x
        (@dite _ (x.1 ∈ c.collarOpens) (Classical.propDecidable _)
          (fun hx ↦ ((collarDerivInv c ⟨x.1, hx⟩).comp
            (collarTangentScale c ⟨x.1, hx⟩ (collarLam c (ρ x.1)))).comp
            (collarDeriv c ⟨x.1, hx⟩))
          (fun _ ↦ ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x.1)) v) = _
    rw [dite_eq_left x.2]
    have h := congrArg (fun T : _ →L[ℝ] _ ↦
        T (collarTangentScale c x (collarLam c (ρ x.1)) (collarDeriv c x v)))
      (collarDeriv_comp_collarDerivInv c x)
    exact h
  have hrho : (colFwd c b₀ x) 0 = ρ x.1 := by simp [colFwd]
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [collarFreqScale_apply_zero, hrho]
    change (((collarDeriv c x (bMap c x.1 v)).2) 0) =
      collarLam c (ρ x.1) * (((collarDeriv c x v).2) 0)
    rw [hb]
    simp
  · intro i
    rw [collarFreqScale_apply_succ]
    change bdryFrameInv b₀ (c.toDiffeomorph x).1 (collarDeriv c x (bMap c x.1 v)).1 i =
      bdryFrameInv b₀ (c.toDiffeomorph x).1 (collarDeriv c x v).1 i
    rw [hb]

private lemma hasMFDerivWithinAt_colInv (c : RhoCollar ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) {z₀ : Euc n}
    (hz₀ : z₀ ∈ range (𝓡∂ (n + 1)) ∩ colDom c b₀) :
    HasMFDerivWithinAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) (colInv c b₀)
      (range (𝓡∂ (n + 1))) z₀ (colFrame c b₀ z₀) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡∂ 1) 1 (TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let eB := extChartAt (𝓡 n) b₀
  have hz0_nonneg : 0 ≤ z₀ 0 := by
    rcases hz₀.1 with ⟨w, hw⟩; rw [← hw]; exact w.2
  have h1 : HasMFDerivAt 𝓘(ℝ, Euc n) (𝓡 n)
      (fun z ↦ eB.symm (halfSpaceLinearEquiv n z).2) z₀
      ((bdryFrame b₀ (eB.symm (halfSpaceLinearEquiv n z₀).2)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
          (halfSpaceLinearEquiv n : Euc n →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)))) := by
    have hopen : IsOpen eB.target := isOpen_bdry_extChartAt_target b₀
    have hmd_eBs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        eB.symm (halfSpaceLinearEquiv n z₀).2 :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) b₀ _ hz₀.2.2).contMDiffAt
        (hopen.mem_nhds hz₀.2.2)).mdifferentiableAt (by simp)
    have htr_eq : bdryFrame b₀ (eB.symm (halfSpaceLinearEquiv n z₀).2) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) eB.symm
          (halfSpaceLinearEquiv n z₀).2 := by
      have hy_src : eB.symm (halfSpaceLinearEquiv n z₀).2 ∈
          (chartAt (EuclideanSpace ℝ (Fin n)) b₀).source := by
        simpa [eB, extChartAt_source] using eB.map_target hz₀.2.2
      have h := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := b₀)
        (x := eB.symm (halfSpaceLinearEquiv n z₀).2) hy_src
      have hright : eB (eB.symm (halfSpaceLinearEquiv n z₀).2) =
          (halfSpaceLinearEquiv n z₀).2 := eB.right_inv hz₀.2.2
      have hran : range (𝓡 n) = Set.univ := by simp
      change (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) b₀).symmL ℝ
          (eB.symm (halfSpaceLinearEquiv n z₀).2) = _
      rw [h, hran, mfderivWithin_univ]
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) eB.symm
          (eB (eB.symm (halfSpaceLinearEquiv n z₀).2)) = _
      rw [hright]
    rw [htr_eq]
    have hlin : HasMFDerivAt 𝓘(ℝ, Euc n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun z ↦ (halfSpaceLinearEquiv n z).2) z₀
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
          (halfSpaceLinearEquiv n : Euc n →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))) :=
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
        (halfSpaceLinearEquiv n : Euc n →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))).hasMFDerivAt
    exact hmd_eBs.hasMFDerivAt.comp z₀ hlin
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, Euc n) (𝓡∂ 1) (fun z ↦ normCoord c (z 0))
      (range (𝓡∂ (n + 1))) z₀ (single0CLM n) := by
    have hlt_nhds : {z : Euc n | z 0 < c.eps} ∈ 𝓝 z₀ :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
        continuous_const).mem_nhds hz₀.2.1
    have hcont : ContinuousWithinAt (fun z ↦ normCoord c (z 0))
        (range (𝓡∂ (n + 1))) z₀ := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ hz₀.1]
      have hval_cont : ContinuousAt
          (fun z : range (𝓡∂ (n + 1)) ↦
            ((normCoord c (z.1 0) : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
              EuclideanHalfSpace 1).1) ⟨z₀, hz₀.1⟩ := by
        have hlin : ContinuousAt
            (fun z : range (𝓡∂ (n + 1)) ↦ single0CLM n z.1) ⟨z₀, hz₀.1⟩ :=
          (single0CLM n).continuous.continuousAt.comp continuous_subtype_val.continuousAt
        refine hlin.congr ?_
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hlt_nhds] with z hz
        rcases z.2 with ⟨w, hw⟩
        have h0 : 0 ≤ z.1 0 := by rw [← hw]; exact w.2
        change single0CLM n z.1 = _
        rw [single0CLM_apply]
        exact (normCoord_val c h0 hz).symm
      have hmid : ContinuousAt
          (fun z : range (𝓡∂ (n + 1)) ↦ (normCoord c (z.1 0) : EuclideanHalfSpace 1))
          ⟨z₀, hz₀.1⟩ :=
        ((Topology.IsInducing.mk
          (f := (Subtype.val : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)))
          rfl).continuousAt_iff
          (f := fun z : range (𝓡∂ (n + 1)) ↦
            (normCoord c (z.1 0) : EuclideanHalfSpace 1))).mpr hval_cont
      exact (Topology.IsInducing.subtypeVal.continuousAt_iff
        (f := fun z : range (𝓡∂ (n + 1)) ↦ normCoord c (z.1 0))).mpr hmid
    refine ⟨hcont, ?_⟩
    have hdom : (extChartAt 𝓘(ℝ, Euc n) z₀).symm ⁻¹' range (𝓡∂ (n + 1)) ∩
        range 𝓘(ℝ, Euc n) = range (𝓡∂ (n + 1)) := by simp
    have hlin : HasFDerivWithinAt (single0CLM n) (single0CLM n) (range (𝓡∂ (n + 1))) z₀ :=
      (single0CLM n).hasFDerivAt.hasFDerivWithinAt
    have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, Euc n) (𝓡∂ 1) z₀
        (fun z ↦ normCoord c (z 0))) (single0CLM n) (range (𝓡∂ (n + 1))) z₀ := by
      refine hlin.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hlt_nhds, self_mem_nhdsWithin] with z hzlt hzran
        rcases hzran with ⟨w, hw⟩
        have h0 : 0 ≤ z 0 := by rw [← hw]; exact w.2
        change ((normCoord c (z 0) : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
          EuclideanHalfSpace 1).1 = single0CLM n z
        rw [single0CLM_apply]
        exact normCoord_val c h0 hzlt
      · change ((normCoord c (z₀ 0) : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
          EuclideanHalfSpace 1).1 = single0CLM n z₀
        rw [single0CLM_apply]
        exact normCoord_val c hz0_nonneg hz₀.2.1
    rw [hdom]
    convert hfd using 1
    · ext v; rfl
    · rfl
  have hpair := h1.hasMFDerivWithinAt.prodMk h2
  let p₀ := (eB.symm (halfSpaceLinearEquiv n z₀).2, normCoord c (z₀ 0))
  have hdiff : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm p₀ :=
    c.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp) p₀
  have hsub := hasMFDerivAt_opens_subtype_val (n := n) (c.toDiffeomorph.symm p₀)
  have hcomp := (hsub.comp p₀ hdiff.hasMFDerivAt).comp_hasMFDerivWithinAt z₀ hpair
  refine ⟨hcomp.1, ?_⟩
  convert hcomp.2 using 1
  · rfl
  · have hp : c.toDiffeomorph (c.toDiffeomorph.symm p₀) = p₀ := c.toDiffeomorph.apply_symm_apply p₀
    have hmf : mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm p₀ =
        collarDerivInv c (c.toDiffeomorph.symm p₀) := by
      change mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm p₀ =
        mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm
          (c.toDiffeomorph (c.toDiffeomorph.symm p₀))
      rw [hp]
    ext v
    simp only [ContinuousLinearMap.comp_apply, hmf]
    rfl

private lemma contMDiffOn_colInv (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) :
    ContMDiffOn 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ (colInv c b₀)
      (range (𝓡∂ (n + 1)) ∩ colDom c b₀) := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  intro z₀ hz₀
  let eB := extChartAt (𝓡 n) b₀
  have hopen : IsOpen eB.target := isOpen_bdry_extChartAt_target b₀
  have h1 : ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓡 n) ∞
      (fun z ↦ eB.symm (halfSpaceLinearEquiv n z).2)
      (range (𝓡∂ (n + 1)) ∩ colDom c b₀) z₀ :=
    (((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) b₀ _ hz₀.2.2).contMDiffAt
      (hopen.mem_nhds hz₀.2.2)).comp z₀
      (contDiff_snd.contMDiff.contMDiffAt.comp z₀
        (halfSpaceLinearEquiv n).contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt
  have h2 : ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓡∂ 1) ∞
      (fun z ↦ normCoord c (z 0)) (range (𝓡∂ (n + 1)) ∩ colDom c b₀) z₀ := by
    have hz0_nonneg : 0 ≤ z₀ 0 := by
      rcases hz₀.1 with ⟨w, hw⟩; rw [← hw]; exact w.2
    rw [contMDiffWithinAt_iff]
    refine ⟨?_, ?_⟩
    · rw [continuousWithinAt_iff_continuousAt_domRestrict _ hz₀]
      have hval_cont : ContinuousAt
          (fun z : (range (𝓡∂ (n + 1)) ∩ colDom c b₀ : Set (Euc n)) ↦
            ((normCoord c (z.1 0) : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
              EuclideanHalfSpace 1).1) ⟨z₀, hz₀⟩ := by
        have hlin : ContinuousAt
            (fun z : (range (𝓡∂ (n + 1)) ∩ colDom c b₀ : Set (Euc n)) ↦
              single0CLM n z.1) ⟨z₀, hz₀⟩ :=
          (single0CLM n).continuous.continuousAt.comp continuous_subtype_val.continuousAt
        refine hlin.congr (Filter.Eventually.of_forall fun z ↦ ?_)
        rcases z.2.1 with ⟨w, hw⟩
        have h0 : 0 ≤ z.1 0 := by rw [← hw]; exact w.2
        change single0CLM n z.1 = _
        rw [single0CLM_apply]
        exact (normCoord_val c h0 z.2.2.1).symm
      have hmid : ContinuousAt
          (fun z : (range (𝓡∂ (n + 1)) ∩ colDom c b₀ : Set (Euc n)) ↦
            (normCoord c (z.1 0) : EuclideanHalfSpace 1)) ⟨z₀, hz₀⟩ :=
        ((Topology.IsInducing.mk
          (f := (Subtype.val : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)))
          rfl).continuousAt_iff
          (f := fun z : (range (𝓡∂ (n + 1)) ∩ colDom c b₀ : Set (Euc n)) ↦
            (normCoord c (z.1 0) : EuclideanHalfSpace 1))).mpr hval_cont
      exact (Topology.IsInducing.subtypeVal.continuousAt_iff
        (f := fun z : (range (𝓡∂ (n + 1)) ∩ colDom c b₀ : Set (Euc n)) ↦
          normCoord c (z.1 0))).mpr hmid
    · have hlin : ContDiffWithinAt ℝ ∞ (single0CLM n)
          (range (𝓡∂ (n + 1)) ∩ colDom c b₀) z₀ :=
        (single0CLM n).contDiff.contDiffWithinAt
      have hdom : (extChartAt 𝓘(ℝ, Euc n) z₀).symm ⁻¹'
          (range (𝓡∂ (n + 1)) ∩ colDom c b₀) ∩ range 𝓘(ℝ, Euc n) =
          range (𝓡∂ (n + 1)) ∩ colDom c b₀ := by simp
      rw [hdom]
      refine hlin.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rcases hz.1 with ⟨w, hw⟩
        have h0 : 0 ≤ z 0 := by rw [← hw]; exact w.2
        change ((normCoord c (z 0) : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
          EuclideanHalfSpace 1).1 = single0CLM n z
        rw [single0CLM_apply]
        exact normCoord_val c h0 hz.2.1
      · change ((normCoord c (z₀ 0) : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :
          EuclideanHalfSpace 1).1 = single0CLM n z₀
        rw [single0CLM_apply]
        exact normCoord_val c hz0_nonneg hz₀.2.1
  have hsub := contMDiff_subtype_val (I := 𝓡∂ (n + 1)) (U := c.collarOpens) (n := ∞)
  exact (hsub.comp c.toDiffeomorph.symm.contMDiff _).comp_contMDiffWithinAt z₀ (h1.prodMk h2)

private lemma contMDiffWithinAt_colFrame_apply (c : RhoCollar ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) {z₀ : Euc n}
    (hz₀ : z₀ ∈ range (𝓡∂ (n + 1)) ∩ colDom c b₀) (u : Euc n) :
    ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun z ↦ (⟨colInv c b₀ z, colFrame c b₀ z u⟩ : TangentBundle (𝓡∂ (n + 1)) X))
      (range (𝓡∂ (n + 1))) z₀ := by
  let S := range (𝓡∂ (n + 1)) ∩ colDom c b₀
  have hS_uniq : UniqueMDiffOn 𝓘(ℝ, Euc n) S :=
    (((𝓡∂ (n + 1)).uniqueDiffOn.inter (isOpen_colDom c b₀))).uniqueMDiffOn
  have htm := (contMDiffOn_colInv c b₀).contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS_uniq
  have hsec : ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓘(ℝ, Euc n)).tangent ∞
      (fun z : Euc n ↦ (⟨z, u⟩ : TangentBundle 𝓘(ℝ, Euc n) (Euc n))) S z₀ := by
    refine contMDiffWithinAt_totalSpace_iff.mpr ⟨contMDiffWithinAt_id, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_const
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun z : Euc n ↦
        tangentMapWithin 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) (colInv c b₀) S ⟨z, u⟩) S z₀ :=
    (htm ⟨z₀, u⟩ hz₀).comp z₀ hsec (fun _ hz ↦ hz)
  have hnhds : S ∈ 𝓝[range (𝓡∂ (n + 1))] z₀ :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((isOpen_colDom c b₀).mem_nhds hz₀.2))
  have hcomp_ran : ContMDiffWithinAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun z : Euc n ↦
        tangentMapWithin 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) (colInv c b₀) S ⟨z, u⟩)
      (range (𝓡∂ (n + 1))) z₀ :=
    hcomp.mono_of_mem_nhdsWithin hnhds
  refine hcomp_ran.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hnhds] with z hz
    have hmf := (hasMFDerivWithinAt_colInv c b₀ hz).mono
      (Set.inter_subset_left (s := range (𝓡∂ (n + 1))) (t := colDom c b₀))
    have heq := hmf.mfderivWithin (hS_uniq z hz)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    exact (DFunLike.congr_fun heq u).symm
  · have hmf := (hasMFDerivWithinAt_colInv c b₀ hz₀).mono
      (Set.inter_subset_left (s := range (𝓡∂ (n + 1))) (t := colDom c b₀))
    have heq := hmf.mfderivWithin (hS_uniq z₀ hz₀)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    exact (DFunLike.congr_fun heq u).symm

end CollarCoords

/-! ### Section 2: Collar-Chart Cosphere Bracket and Interior Compatibility -/

section CollarBracket

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

private def colLift (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    (p : Euc n × Euc n) : TangentBundle (𝓡∂ (n + 1)) X :=
  ⟨colInv c b₀ p.1,
    colFrame c b₀ p.1
      (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2)⟩

private def colCovector (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    (q : UnitTangentBundle n X) : Euc n :=
  @dite _ (q.proj ∈ c.collarOpens) (Classical.propDecidable _)
    (fun hx ↦
      ∑ j : Fin (n + 1),
        ⟪q.toTangent.2,
          collarDerivInv c ⟨q.proj, hx⟩
            (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hx⟩).1
                (halfSpaceLinearEquiv n (eucBasis n j)).2,
              EuclideanSpace.single (0 : Fin 1) ((eucBasis n j : Euc n) 0))⟫_ℝ •
          (eucBasis n j : Euc n))
    (fun _ ↦ 0)

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma colLift_inner (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {p : Euc n × Euc n} (hp : p.1 ∈ colDom c b₀)
    (v : TangentSpace (𝓡∂ (n + 1)) (colInv c b₀ p.1)) :
    ⟪(colLift c b₀ p).2, v⟫_ℝ =
      ⟪p.2, colFrameInv c b₀ (colInvSub c b₀ p.1) v⟫_ℝ := by
  have hv : v = colFrame c b₀ p.1 (colFrameInv c b₀ (colInvSub c b₀ p.1) v) :=
    (colFrame_comp_colFrameInv c b₀ hp v).symm
  calc ⟪(colLift c b₀ p).2, v⟫_ℝ
      = ⟪colFrame c b₀ p.1
            (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2),
          colFrame c b₀ p.1 (colFrameInv c b₀ (colInvSub c b₀ p.1) v)⟫_ℝ := by
        conv_lhs => rw [hv]
        rfl
    _ = ⟪p.2, colFrameInv c b₀ (colInvSub c b₀ p.1) v⟫_ℝ :=
        gramOp_gramInv_inner (colInv c b₀ p.1) (colFrame_injective c b₀ hp) _ _

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma colLift_snd_ne_zero (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {p : Euc n × Euc n} (hp : p.1 ∈ colDom c b₀) (hη : p.2 ≠ 0) :
    (colLift c b₀ p).2 ≠ 0 := by
  intro h0
  apply hη
  apply ext_inner_right ℝ
  intro w
  have h1 := colLift_inner c b₀ hp (colFrame c b₀ p.1 w)
  have h0' : ⟪(colLift c b₀ p).2, colFrame c b₀ p.1 w⟫_ℝ = 0 := by
    rw [h0]
    exact inner_zero_left _
  rw [h0', colFrameInv_comp_colFrame c b₀ hp] at h1
  exact h1.symm.trans (inner_zero_left w).symm

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma colLift_colCovector (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {q : UnitTangentBundle n X} (hq : q.proj ∈ c.collarOpens)
    (hsrc : (c.toDiffeomorph ⟨q.proj, hq⟩).1 ∈ (extChartAt (𝓡 n) b₀).source) :
    colLift c b₀ (colFwd c b₀ ⟨q.proj, hq⟩, colCovector c b₀ q) = q.toTangent := by
  have hz_dom : colFwd c b₀ ⟨q.proj, hq⟩ ∈ colDom c b₀ := by
    refine ⟨?_, ?_⟩
    · simp only [colFwd, halfSpaceLinearEquiv_symm_apply_zero]
      rw [← c.snd_eq_rho ⟨q.proj, hq⟩]
      exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp (c.toDiffeomorph ⟨q.proj, hq⟩).2.2
    · simp only [colFwd, ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt (𝓡 n) b₀).map_source hsrc
  have hsub : colInvSub c b₀ (colFwd c b₀ ⟨q.proj, hq⟩) = ⟨q.proj, hq⟩ :=
    colInvSub_colFwd c b₀ hsrc
  have hbase : colInv c b₀ (colFwd c b₀ ⟨q.proj, hq⟩) = q.proj :=
    congrArg Subtype.val hsub
  have hcov_inner : ∀ w : Euc n,
      ⟪colCovector c b₀ q, w⟫_ℝ =
        ⟪q.toTangent.2,
          collarDerivInv c ⟨q.proj, hq⟩
            (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1 (halfSpaceLinearEquiv n w).2,
              EuclideanSpace.single (0 : Fin 1) (w 0))⟫_ℝ := by
    intro w
    let L : Euc n →L[ℝ] TangentSpace (𝓡∂ (n + 1)) q.proj :=
      (collarDerivInv c ⟨q.proj, hq⟩).comp
        (((bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
            (halfSpaceLinearEquiv n : Euc n →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)))).prod
          (single0CLM n))
    have hL : ∀ u : Euc n, L u = collarDerivInv c ⟨q.proj, hq⟩
        (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1 (halfSpaceLinearEquiv n u).2,
          EuclideanSpace.single (0 : Fin 1) (u 0)) := fun u ↦ by
      change collarDerivInv c ⟨q.proj, hq⟩
        (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1 (halfSpaceLinearEquiv n u).2,
          single0CLM n u) = _
      rw [single0CLM_apply]
    have h1 : ∀ j : Fin (n + 1),
        ⟪colCovector c b₀ q, (eucBasis n j : Euc n)⟫_ℝ = ⟪q.toTangent.2, L (eucBasis n j)⟫_ℝ := by
      intro j
      rw [hL]
      dsimp only [colCovector]
      rw [dite_eq_left hq]
      simp [sum_inner, EuclideanSpace.inner_single_right, PiLp.single_apply]
    calc ⟪colCovector c b₀ q, w⟫_ℝ
        = ⟪colCovector c b₀ q,
            ∑ j : Fin (n + 1),
              ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n)⟫_ℝ := by
          rw [(eucBasis n).sum_repr' w]
      _ = ∑ j : Fin (n + 1), ⟪(eucBasis n j : Euc n), w⟫_ℝ *
            ⟪q.toTangent.2, L (eucBasis n j)⟫_ℝ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, h1 j]
      _ = ⟪q.toTangent.2,
            L (∑ j : Fin (n + 1),
              ⟪(eucBasis n j : Euc n), w⟫_ℝ • (eucBasis n j : Euc n))⟫_ℝ := by
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_right]
      _ = ⟪q.toTangent.2, L w⟫_ℝ := by rw [(eucBasis n).sum_repr' w]
      _ = _ := by rw [hL w]
  change (⟨colInv c b₀ (colFwd c b₀ ⟨q.proj, hq⟩),
      (colLift c b₀ (colFwd c b₀ ⟨q.proj, hq⟩, colCovector c b₀ q)).2⟩ :
      TangentBundle (𝓡∂ (n + 1)) X) = ⟨q.proj, q.toTangent.2⟩
  refine totalSpace_ext_inner hbase fun v ↦ (colLift_inner c b₀ hz_dom _).trans ?_
  have hfr : ∀ (y : c.collarOpens) (hy : y = ⟨q.proj, hq⟩),
      colFrameInv c b₀ y
        (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) (congrArg Subtype.val hy).symm) v) =
      colFrameInv c b₀ ⟨q.proj, hq⟩ v := by
    rintro _ rfl
    rfl
  change ⟪colCovector c b₀ q,
      colFrameInv c b₀ (colInvSub c b₀ (colFwd c b₀ ⟨q.proj, hq⟩))
        (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) (congrArg Subtype.val hsub).symm) v)⟫_ℝ =
    ⟪q.toTangent.2, v⟫_ℝ
  rw [hfr _ hsub, hcov_inner]
  have hv_rec : collarDerivInv c ⟨q.proj, hq⟩
      (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1
        (halfSpaceLinearEquiv n (colFrameInv c b₀ ⟨q.proj, hq⟩ v)).2,
        EuclideanSpace.single (0 : Fin 1) ((colFrameInv c b₀ ⟨q.proj, hq⟩ v) 0)) = v := by
    let w : TangentSpace (𝓡 n) (c.toDiffeomorph ⟨q.proj, hq⟩).1 × EuclideanSpace ℝ (Fin 1) :=
      collarDeriv c ⟨q.proj, hq⟩ v
    have hcf : colFrameInv c b₀ ⟨q.proj, hq⟩ v =
        (halfSpaceLinearEquiv n).symm
          (w.2 0, bdryFrameInv b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1 w.1) :=
      rfl
    rw [hcf, ContinuousLinearEquiv.apply_symm_apply, halfSpaceLinearEquiv_symm_apply_zero]
    dsimp only
    rw [bdryFrame_comp_bdryFrameInv b₀ _ hsrc]
    have hsnd : EuclideanSpace.single (0 : Fin 1) (w.2 0) = w.2 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp
    rw [hsnd]
    exact DFunLike.congr_fun (collarDerivInv_comp_collarDeriv c ⟨q.proj, hq⟩) v
  rw [hv_rec]

private lemma contMDiffWithinAt_colLift (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    {p₀ : Euc n × Euc n} (hp₀ : p₀.1 ∈ range (𝓡∂ (n + 1)) ∩ colDom c b₀) :
    ContMDiffWithinAt 𝓘(ℝ, Euc n × Euc n) (𝓡∂ (n + 1)).tangent ∞ (colLift c b₀)
      (range (𝓡∂ (n + 1)) ×ˢ Set.univ) p₀ := by
  have hG : ContDiffWithinAt ℝ ∞ (fun z ↦ gramOp (colInv c b₀ z) (colFrame c b₀ z))
      (range (𝓡∂ (n + 1))) p₀.1 :=
    contDiffWithinAt_gramOp fun j ↦
      contMDiffWithinAt_colFrame_apply c b₀ hp₀ (eucBasis n j)
  have hGinv : ContDiffWithinAt ℝ ∞
      (fun z ↦ Ring.inverse (gramOp (colInv c b₀ z) (colFrame c b₀ z)))
      (range (𝓡∂ (n + 1))) p₀.1 :=
    contDiffWithinAt_ringInverse_comp hG (isUnit_gramOp _ (colFrame_injective c b₀ hp₀.2))
  let S := (range (𝓡∂ (n + 1)) ×ˢ Set.univ : Set (Euc n × Euc n))
  have hcoeff : ∀ j : Fin (n + 1), ContMDiffWithinAt 𝓘(ℝ, Euc n × Euc n) 𝓘(ℝ) ∞
      (fun p : Euc n × Euc n ↦
        (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) j) S p₀ := fun j ↦ by
    have hv : ContDiffWithinAt ℝ ∞
        (fun p : Euc n × Euc n ↦
          Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) S p₀ :=
      (hGinv.comp p₀ contDiffWithinAt_fst (fun _ (hp : _ ∈ S) ↦ hp.1)).clm_apply
        contDiffWithinAt_snd
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp_contDiffWithinAt p₀
      hv).contMDiffWithinAt
  have hsum : ContMDiffWithinAt 𝓘(ℝ, Euc n × Euc n) (𝓡∂ (n + 1)).tangent ∞
      (fun p : Euc n × Euc n ↦
        (⟨colInv c b₀ p.1,
          ∑ j : Fin (n + 1),
            (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) j •
              colFrame c b₀ p.1 (eucBasis n j)⟩ : TangentBundle (𝓡∂ (n + 1)) X)) S p₀ := by
    have hbase : ContMDiffWithinAt 𝓘(ℝ, Euc n × Euc n) (𝓡∂ (n + 1)) ∞
        (fun p : Euc n × Euc n ↦ colInv c b₀ p.1) S p₀ :=
      (((contMDiffOn_colInv c b₀ p₀.1 hp₀).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds ((isOpen_colDom c b₀).mem_nhds hp₀.2)))).comp p₀
        contDiffWithinAt_fst.contMDiffWithinAt (fun _ (hp : _ ∈ S) ↦ hp.1))
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨hbase, ?_⟩
    let tr0 := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) (colInv c b₀ p₀.1)
    have htr_each : ∀ j : Fin (n + 1), ContMDiffWithinAt 𝓘(ℝ, Euc n × Euc n) 𝓘(ℝ, Euc n) ∞
        (fun p : Euc n × Euc n ↦
          (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) j •
            (tr0 ⟨colInv c b₀ p.1, colFrame c b₀ p.1 (eucBasis n j)⟩).2) S p₀ := fun j ↦ by
      have hfr_j := (contMDiffWithinAt_colFrame_apply c b₀ hp₀ (eucBasis n j)).comp p₀
        contDiffWithinAt_fst.contMDiffWithinAt (fun _ (hp : _ ∈ S) ↦ hp.1)
      exact (hcoeff j).smul (contMDiffWithinAt_totalSpace_iff.mp hfr_j).2
    have htr_sum : ContMDiffWithinAt 𝓘(ℝ, Euc n × Euc n) 𝓘(ℝ, Euc n) ∞
        (fun p : Euc n × Euc n ↦
          ∑ j : Fin (n + 1),
            (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) j •
              (tr0 ⟨colInv c b₀ p.1, colFrame c b₀ p.1 (eucBasis n j)⟩).2) S p₀ :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr
        (ContDiffWithinAt.sum fun j _ ↦ contMDiffWithinAt_iff_contDiffWithinAt.mp (htr_each j))
    refine htr_sum.congr_of_eventuallyEq ?_ ?_
    · have hbase_mem : ∀ᶠ p in 𝓝[S] p₀, colInv c b₀ p.1 ∈ tr0.baseSet :=
        hbase.continuousWithinAt.preimage_mem_nhdsWithin
          (tr0.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
      filter_upwards [hbase_mem] with p hp
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr0 hp, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr0 hp]
    · have hp0 : colInv c b₀ p₀.1 ∈ tr0.baseSet :=
        mem_baseSet_trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) (colInv c b₀ p₀.1)
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr0 hp0, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr0 hp0]
  have hrep : ∀ p : Euc n × Euc n,
      (⟨colInv c b₀ p.1,
        ∑ j : Fin (n + 1),
          (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) j •
            colFrame c b₀ p.1 (eucBasis n j)⟩ : TangentBundle (𝓡∂ (n + 1)) X) =
        colLift c b₀ p := fun p ↦ by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [colLift]
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    exact (Finset.sum_congr rfl fun j _ ↦ by
      change (Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2) j •
          EuclideanSpace.basisFun (Fin (n + 1)) ℝ j =
        ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ j,
          Ring.inverse (gramOp (colInv c b₀ p.1) (colFrame c b₀ p.1)) p.2⟫_ℝ •
          EuclideanSpace.basisFun (Fin (n + 1)) ℝ j
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]).trans
      ((eucBasis n).sum_repr' _)
  exact hsum.congr (fun p _ ↦ (hrep p).symm) (hrep p₀).symm

private lemma contDiffWithinAt_homogExt_comp_colLift (c : RhoCollar ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (m : ℝ)
    (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {p₀ : Euc n × Euc n} (hp₀ : p₀.1 ∈ range (𝓡∂ (n + 1)) ∩ colDom c b₀) (hη : p₀.2 ≠ 0) :
    ContDiffWithinAt ℝ ∞ (UnitTangentBundle.homogExt m f ∘ colLift c b₀)
      (range (𝓡∂ (n + 1)) ×ˢ Set.univ) p₀ := by
  have hlift := contMDiffWithinAt_colLift c b₀ hp₀
  have hne : (colLift c b₀ p₀).2 ≠ 0 := colLift_snd_ne_zero c b₀ hp₀.2 hη
  have hhom : ContMDiffAt (𝓡∂ (n + 1)).tangent 𝓘(ℝ, ℂ) ∞
      (UnitTangentBundle.homogExt m f) (colLift c b₀ p₀) :=
    (UnitTangentBundle.contMDiffOn_homogExt m f _ hne).contMDiffAt (tangent_ne_zero_mem_nhds hne)
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (hhom.comp_contMDiffWithinAt p₀ hlift)

/-- Collar-chart cosphere $\mathrm{b}$-Poisson bracket, smooth up to $\partial X$. -/
def colBracket (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (q : UnitTangentBundle n X) : ℂ :=
  @dite _ (q.proj ∈ c.collarOpens) (Classical.propDecidable _)
    (fun hq ↦
      collarPoissonBracket (collarLam c) (range (𝓡∂ (n + 1)) ×ˢ Set.univ)
        (UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀)
        (UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀)
        (colFwd c b₀ ⟨q.proj, hq⟩, colCovector c b₀ q))
    (fun _ ↦ 0)

lemma contMDiffAt_colBracket (c : RhoCollar ρ) (b₀ : ↥((𝓡∂ (n + 1)).boundary X))
    (m₁ m₂ : ℝ) (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q₀ : UnitTangentBundle n X} (hq₀ : q₀.proj ∈ c.collarOpens)
    (hsrc : (c.toDiffeomorph ⟨q₀.proj, hq₀⟩).1 ∈ (extChartAt (𝓡 n) b₀).source) :
    ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, ℂ) ∞ (colBracket c b₀ m₁ m₂ f g) q₀ := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let S : Set (Euc n × Euc n) := range (𝓡∂ (n + 1)) ×ˢ Set.univ
  have hS_uniq : UniqueDiffOn ℝ S := (𝓡∂ (n + 1)).uniqueDiffOn.prod uniqueDiffOn_univ
  let p₀ : Euc n × Euc n := (colFwd c b₀ ⟨q₀.proj, hq₀⟩, colCovector c b₀ q₀)
  have hp₀_ran : p₀.1 ∈ range (𝓡∂ (n + 1)) := by
    refine ⟨⟨p₀.1, ?_⟩, rfl⟩
    simp only [p₀, colFwd, halfSpaceLinearEquiv_symm_apply_zero]
    rw [← c.snd_eq_rho ⟨q₀.proj, hq₀⟩]
    exact (c.toDiffeomorph ⟨q₀.proj, hq₀⟩).2.1.2
  have hp₀_dom : p₀.1 ∈ colDom c b₀ := by
    refine ⟨?_, ?_⟩
    · simp only [p₀, colFwd, halfSpaceLinearEquiv_symm_apply_zero]
      rw [← c.snd_eq_rho ⟨q₀.proj, hq₀⟩]
      exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp (c.toDiffeomorph ⟨q₀.proj, hq₀⟩).2.2
    · simp only [p₀, colFwd, ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt (𝓡 n) b₀).map_source hsrc
  have hp₀_S : p₀ ∈ S := ⟨hp₀_ran, Set.mem_univ _⟩
  have hη₀ : p₀.2 ≠ 0 :=
    covector_ne_zero_of_lift_eq (colLift_colCovector c b₀ hq₀ hsrc)
      (by dsimp only [colLift]; simp only [map_zero]; rfl)
  have hA := contDiffWithinAt_homogExt_comp_colLift c b₀ m₁ f ⟨hp₀_ran, hp₀_dom⟩ hη₀
  have hB := contDiffWithinAt_homogExt_comp_colLift c b₀ m₂ g ⟨hp₀_ran, hp₀_dom⟩ hη₀
  have hbr : ContDiffWithinAt ℝ ∞
      (collarPoissonBracket (collarLam c) S
        (UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀)
        (UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀)) S p₀ := by
    have hlam : ContDiffWithinAt ℝ ∞ (fun p : Euc n × Euc n ↦ (collarLam c (p.1 0) : ℂ)) S p₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt p₀
        (((contDiff_collarLam c).contDiffAt.comp p₀.1
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.contDiffAt
          ).comp_contDiffWithinAt p₀ contDiffWithinAt_fst)
    have hfdA : ∀ v, ContDiffWithinAt ℝ ∞
        (fun p ↦ fderivWithin ℝ (UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀) S p v) S p₀ :=
      fun v ↦ hA.fderivWithin_right_apply contDiffWithinAt_const hS_uniq (by simp) hp₀_S
    have hfdB : ∀ v, ContDiffWithinAt ℝ ∞
        (fun p ↦ fderivWithin ℝ (UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀) S p v) S p₀ :=
      fun v ↦ hB.fderivWithin_right_apply contDiffWithinAt_const hS_uniq (by simp) hp₀_S
    exact (hlam.mul (((hfdA _).mul (hfdB _)).sub ((hfdA _).mul (hfdB _)))).add
      (ContDiffWithinAt.sum fun _ _ ↦ ((hfdA _).mul (hfdB _)).sub ((hfdA _).mul (hfdB _)))
  have hUcol_nhds : UnitTangentBundle.proj ⁻¹' colChartSet c b₀ ∈ 𝓝 q₀ :=
    UnitTangentBundle.continuous_proj.continuousAt.preimage_mem_nhds
      ((isOpen_colChartSet c b₀).mem_nhds ⟨hq₀, hsrc⟩)
  let fwd : UnitTangentBundle n X → Euc n := fun q ↦
    @dite _ (q.proj ∈ c.collarOpens) (Classical.propDecidable _)
      (fun hq ↦ colFwd c b₀ ⟨q.proj, hq⟩) (fun _ ↦ 0)
  have hfwd_sm : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞ fwd q₀ := by
    let U : TopologicalSpace.Opens (UnitTangentBundle n X) :=
      ⟨UnitTangentBundle.proj ⁻¹' c.collarOpens,
        c.collarOpens.isOpen.preimage UnitTangentBundle.continuous_proj⟩
    rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨q₀, hq₀⟩)]
    have hproj_sub : ContMDiff (𝓡∂ (2 * n + 1)) (𝓡∂ (n + 1)) ∞
        (fun q : U ↦ (⟨q.1.proj, q.2⟩ : c.collarOpens)) :=
      (ContMDiff.subtypeVal_comp_iff c.collarOpens _).mp
        (UnitTangentBundle.contMDiff_proj.comp (contMDiff_subtype_val (I := 𝓡∂ (2 * n + 1))))
    have hsrc_ch : (c.toDiffeomorph ⟨q₀.proj, hq₀⟩).1 ∈
        (chartAt (EuclideanSpace ℝ (Fin n)) b₀).source := by
      simpa [extChartAt_source] using hsrc
    have heB_at : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun q : U ↦ extChartAt (𝓡 n) b₀ (c.toDiffeomorph ⟨q.1.proj, q.2⟩).1) ⟨q₀, hq₀⟩ :=
      ((contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := b₀) _ hsrc_ch).contMDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin n)) b₀).open_source.mem_nhds hsrc_ch)).comp
        (⟨q₀, hq₀⟩ : U)
        ((contMDiff_fst.comp c.toDiffeomorph.contMDiff).comp hproj_sub ⟨q₀, hq₀⟩)
    have hrho_at : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ) ∞
        (fun q : U ↦ ρ q.1.proj) ⟨q₀, hq₀⟩ :=
      (ρ.contMDiff.comp UnitTangentBundle.contMDiff_proj).comp
        (contMDiff_subtype_val (I := 𝓡∂ (2 * n + 1))) ⟨q₀, hq₀⟩
    have hpair := (halfSpaceLinearEquiv n).symm.contDiff.contMDiff.contMDiffAt.comp
      (⟨q₀, hq₀⟩ : U) (hrho_at.prodMk_space heB_at)
    refine hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [fwd, Function.comp_apply]
    have hq : q.1.proj ∈ c.collarOpens := q.2
    rw [dite_eq_left hq]
    rfl
  have hcov_sm : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞ (colCovector c b₀) q₀ := by
    have hsm_sum : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n) ∞
        (fun q : UnitTangentBundle n X ↦
          ∑ j : Fin (n + 1),
            ⟪q.toTangent.2,
              @dite _ (q.proj ∈ c.collarOpens) (Classical.propDecidable _)
                (fun hq ↦ collarDerivInv c ⟨q.proj, hq⟩
                  (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1
                      (halfSpaceLinearEquiv n (eucBasis n j)).2,
                    EuclideanSpace.single (0 : Fin 1) ((eucBasis n j : Euc n) 0)))
                (fun _ ↦ 0)⟫_ℝ • (eucBasis n j : Euc n)) q₀ := by
      refine contMDiffAt_finsetSum fun j _ ↦ ?_
      have hmap : MapsTo fwd (UnitTangentBundle.proj ⁻¹' colChartSet c b₀)
          (range (𝓡∂ (n + 1))) := by
        rintro q ⟨hq, _⟩
        refine ⟨⟨fwd q, ?_⟩, rfl⟩
        dsimp only [fwd]
        rw [dite_eq_left hq]
        simp only [colFwd, halfSpaceLinearEquiv_symm_apply_zero]
        rw [← c.snd_eq_rho ⟨q.proj, hq⟩]
        exact (c.toDiffeomorph ⟨q.proj, hq⟩).2.1.2
      have hfr_q : ContMDiffAt (𝓡∂ (2 * n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun q : UnitTangentBundle n X ↦
            (⟨colInv c b₀ (fwd q), colFrame c b₀ (fwd q) (eucBasis n j)⟩ :
              TangentBundle (𝓡∂ (n + 1)) X)) q₀ := by
        have hfwd0 : fwd q₀ = p₀.1 := by dsimp only [fwd, p₀]; rw [dite_eq_left hq₀]
        have hfr0 := contMDiffWithinAt_colFrame_apply c b₀ ⟨hp₀_ran, hp₀_dom⟩ (eucBasis n j)
        rw [← hfwd0] at hfr0
        have hcomp := hfr0.comp q₀
          (hfwd_sm.contMDiffWithinAt (s := UnitTangentBundle.proj ⁻¹' colChartSet c b₀)) hmap
        exact hcomp.contMDiffAt hUcol_nhds
      have hsec_q : ContMDiffAt (𝓡∂ (2 * n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun q : UnitTangentBundle n X ↦
            (⟨q.proj,
              @dite _ (q.proj ∈ c.collarOpens) (Classical.propDecidable _)
                (fun hq ↦ collarDerivInv c ⟨q.proj, hq⟩
                  (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1
                      (halfSpaceLinearEquiv n (eucBasis n j)).2,
                    EuclideanSpace.single (0 : Fin 1) ((eucBasis n j : Euc n) 0)))
                (fun _ ↦ 0)⟩ : TangentBundle (𝓡∂ (n + 1)) X)) q₀ := by
        refine hfr_q.congr_of_eventuallyEq ?_
        filter_upwards [hUcol_nhds] with q ⟨hq, hqsrc⟩
        have hsub : colInvSub c b₀ (fwd q) = ⟨q.proj, hq⟩ := by
          dsimp only [fwd]
          rw [dite_eq_left hq]
          exact colInvSub_colFwd c b₀ hqsrc
        have hbase : colInv c b₀ (fwd q) = q.proj := congrArg Subtype.val hsub
        have h2 : (extChartAt (𝓡 n) b₀).symm (halfSpaceLinearEquiv n (fwd q)).2 =
            (c.toDiffeomorph ⟨q.proj, hq⟩).1 := by
          dsimp only [fwd, colFwd]
          rw [dite_eq_left hq, ContinuousLinearEquiv.apply_symm_apply]
          exact (extChartAt (𝓡 n) b₀).left_inv hqsrc
        refine TotalSpace.ext hbase.symm ?_
        rw [dite_eq_left hq]
        have hheq : ∀ (y : c.collarOpens) (hy : y = ⟨q.proj, hq⟩)
            (b : ↥((𝓡∂ (n + 1)).boundary X)) (hb : b = (c.toDiffeomorph ⟨q.proj, hq⟩).1),
            collarDerivInv c ⟨q.proj, hq⟩
              (bdryFrame b₀ (c.toDiffeomorph ⟨q.proj, hq⟩).1
                  (halfSpaceLinearEquiv n (eucBasis n j)).2,
                EuclideanSpace.single (0 : Fin 1) ((eucBasis n j : Euc n) 0)) ≍
            collarDerivInv c y
              (bdryFrame b₀ b (halfSpaceLinearEquiv n (eucBasis n j)).2,
                single0CLM n (eucBasis n j)) := by
          rintro _ rfl _ rfl
          rw [single0CLM_apply]
        exact hheq (colInvSub c b₀ (fwd q)) hsub _ h2
      exact ((UnitTangentBundle.contMDiff_toTangent q₀).inner_bundle hsec_q).smul
        contMDiffAt_const
    refine hsm_sum.congr_of_eventuallyEq ?_
    filter_upwards [hUcol_nhds] with q ⟨hq, _⟩
    dsimp only [colCovector]
    rw [dite_eq_left hq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left hq]
  have hpair_sm : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, Euc n × Euc n) ∞
      (fun q : UnitTangentBundle n X ↦ (fwd q, colCovector c b₀ q)) q₀ :=
    hfwd_sm.prodMk_space hcov_sm
  have hpair_maps : MapsTo (fun q : UnitTangentBundle n X ↦ (fwd q, colCovector c b₀ q))
      (UnitTangentBundle.proj ⁻¹' colChartSet c b₀) S := by
    rintro q ⟨hq, _⟩
    refine ⟨⟨⟨fwd q, ?_⟩, rfl⟩, Set.mem_univ _⟩
    dsimp only [fwd]
    rw [dite_eq_left hq]
    simp only [colFwd, halfSpaceLinearEquiv_symm_apply_zero]
    rw [← c.snd_eq_rho ⟨q.proj, hq⟩]
    exact (c.toDiffeomorph ⟨q.proj, hq⟩).2.1.2
  have hcomp : ContMDiffAt (𝓡∂ (2 * n + 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : UnitTangentBundle n X ↦
        collarPoissonBracket (collarLam c) S
          (UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀)
          (UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀)
          (fwd q, colCovector c b₀ q)) q₀ := by
    have h0 : (fwd q₀, colCovector c b₀ q₀) = p₀ := by
      dsimp only [p₀, fwd]
      rw [dite_eq_left hq₀]
    rw [← h0] at hbr
    exact (hbr.contMDiffWithinAt.comp q₀ hpair_sm.contMDiffWithinAt hpair_maps).contMDiffAt
      hUcol_nhds
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hUcol_nhds] with q ⟨hq, _⟩
  dsimp only [colBracket, fwd]
  rw [dite_eq_left hq, dite_eq_left hq]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma collarFreqScale_snd_inner (lam : ℝ → ℝ) (p : Euc n × Euc n) (w : Euc n) :
    ⟪(collarFreqScale lam p).2, w⟫_ℝ = ⟪p.2, (collarFreqScale lam (p.1, w)).2⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    collarFreqScale_apply_zero, collarFreqScale_apply_succ]
  ring

lemma colBracket_eq_intBracket (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (b₀ : ↥((𝓡∂ (n + 1)).boundary X)) (x₀ : X) (m₁ m₂ : ℝ)
    (f g : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {q : UnitTangentBundle n X} (hq_col : q.proj ∈ c.collarOpens)
    (hsrc_b : (c.toDiffeomorph ⟨q.proj, hq_col⟩).1 ∈ (extChartAt (𝓡 n) b₀).source)
    (hsrc_x : q.proj ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hpos : 0 < ρ q.proj) :
    colBracket c b₀ m₁ m₂ f g q = intBracket c x₀ m₁ m₂ f g q := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let e := extChartAt (𝓡∂ (n + 1)) x₀
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x₀
  let S : Set (Euc n × Euc n) := range (𝓡∂ (n + 1)) ×ˢ Set.univ
  let z_e := e q.proj
  let z_c := colFwd c b₀ ⟨q.proj, hq_col⟩
  let φ : Euc n → Euc n := fun z ↦
    @dite _ (e.symm z ∈ c.collarOpens) (Classical.propDecidable _)
      (fun h ↦ colFwd c b₀ ⟨e.symm z, h⟩) (fun _ ↦ 0)
  let ψ : Euc n → Euc n := e ∘ colInv c b₀
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint q.proj := (hρ.pos_iff_isInteriorPoint _).mp hpos
  have hz_e_tgt : z_e ∈ e.target := e.map_source hsrc_x
  have hnhds_e : e.target ∈ 𝓝 z_e :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := 𝓡∂ (n + 1)) (k := ∞) (by simp) x₀ hsrc_x hint
  have hz_c_pos : 0 < z_c 0 := by simpa [z_c, colFwd] using hpos
  have hz_c_dom : z_c ∈ colDom c b₀ := by
    refine ⟨?_, ?_⟩
    · simp only [z_c, colFwd, halfSpaceLinearEquiv_symm_apply_zero]
      rw [← c.snd_eq_rho ⟨q.proj, hq_col⟩]
      exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp
        (c.toDiffeomorph ⟨q.proj, hq_col⟩).2.2
    · simp only [z_c, colFwd, ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt (𝓡 n) b₀).map_source hsrc_b
  have hnhds_c_ran : range (𝓡∂ (n + 1)) ∈ 𝓝 z_c := by
    have hopen : IsOpen {z : Euc n | 0 < z 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
    exact Filter.mem_of_superset (hopen.mem_nhds hz_c_pos) fun z hz ↦ ⟨⟨z, le_of_lt hz⟩, rfl⟩
  have hnhds_c : range (𝓡∂ (n + 1)) ∩ colDom c b₀ ∈ 𝓝 z_c :=
    Filter.inter_mem hnhds_c_ran ((isOpen_colDom c b₀).mem_nhds hz_c_dom)
  have hφ_pt : φ z_e = z_c := by
    have hleft : e.symm z_e = q.proj := e.left_inv hsrc_x
    dsimp only [φ]
    rw [dite_eq_left (by rwa [hleft])]
    congr 1
    exact Subtype.ext hleft
  have hsymm_cont : ContinuousAt e.symm z_e :=
    (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) x₀ _ hz_e_tgt).continuousAt hnhds_e
  have hcolInv_at : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ (colInv c b₀) z_c :=
    (contMDiffOn_colInv c b₀ z_c ⟨⟨⟨z_c, hz_c_pos.le⟩, rfl⟩, hz_c_dom⟩).contMDiffAt hnhds_c
  have hcolInv_cont : ContinuousAt (colInv c b₀) z_c := hcolInv_at.continuousAt
  have hsrc_x_ch : q.proj ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
    simpa [e, extChartAt_source] using hsrc_x
  have hsrc_x_nhds : e.source ∈ 𝓝 q.proj := by
    simpa [e, extChartAt_source] using
      (chartAt (EuclideanHalfSpace (n + 1)) x₀).open_source.mem_nhds hsrc_x_ch
  have hψ_cd : ContDiffAt ℝ 2 ψ (φ z_e) := by
    rw [hφ_pt]
    have he_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) ∞ e (colInv c b₀ z_c) := by
      have : colInv c b₀ z_c = q.proj := congrArg Subtype.val (colInvSub_colFwd c b₀ hsrc_b)
      rw [this]
      exact (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := x₀) q.proj
        hsrc_x_ch).contMDiffAt (by simpa [e, extChartAt_source] using hsrc_x_nhds)
    exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp z_c hcolInv_at)).of_le (by simp)
  have hφ_cd : ContDiffAt ℝ 2 φ z_e := by
    have hsymm_at : ContMDiffAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) ∞ e.symm z_e :=
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) x₀ z_e hz_e_tgt).contMDiffAt hnhds_e
    have hcol_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) ∞
        (fun x : X ↦ @dite _ (x ∈ c.collarOpens) (Classical.propDecidable _)
          (fun h ↦ colFwd c b₀ ⟨x, h⟩) (fun _ ↦ 0)) q.proj := by
      rw [← contMDiffAt_subtype_iff (U := c.collarOpens) (x := ⟨q.proj, hq_col⟩)]
      have hsrc_b_ch : (c.toDiffeomorph ⟨q.proj, hq_col⟩).1 ∈
          (chartAt (EuclideanSpace ℝ (Fin n)) b₀).source := by
        simpa [extChartAt_source] using hsrc_b
      have heB_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun x : c.collarOpens ↦ extChartAt (𝓡 n) b₀ (c.toDiffeomorph x).1) ⟨q.proj, hq_col⟩ :=
        ((contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := b₀) _ hsrc_b_ch).contMDiffAt
          ((chartAt (EuclideanSpace ℝ (Fin n)) b₀).open_source.mem_nhds hsrc_b_ch)).comp
          (⟨q.proj, hq_col⟩ : c.collarOpens)
          ((contMDiff_fst.comp c.toDiffeomorph.contMDiff) ⟨q.proj, hq_col⟩)
      have hrho_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x : c.collarOpens ↦ ρ x.1)
          ⟨q.proj, hq_col⟩ :=
        (ρ.contMDiff.comp (contMDiff_subtype_val (I := 𝓡∂ (n + 1)))) ⟨q.proj, hq_col⟩
      have hpair := (halfSpaceLinearEquiv n).symm.contDiff.contMDiff.contMDiffAt.comp
        (⟨q.proj, hq_col⟩ : c.collarOpens) (hrho_at.prodMk_space heB_at)
      refine hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [Function.comp_apply, colFwd]
    have hcomp : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) ∞ φ z_e := by
      have : e.symm z_e = q.proj := e.left_inv hsrc_x
      rw [← this] at hcol_at
      exact hcol_at.comp z_e hsymm_at
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).of_le (by simp)
  have hcolChart_mem : colChartSet c b₀ ∈ 𝓝 (e.symm z_e) := by
    rw [e.left_inv hsrc_x]
    exact (isOpen_colChartSet c b₀).mem_nhds ⟨hq_col, hsrc_b⟩
  have hinvL : ∀ᶠ z in 𝓝 z_e, ψ (φ z) = z := by
    filter_upwards [hnhds_e, hsymm_cont.preimage_mem_nhds hcolChart_mem] with z hz ⟨hx, hxb⟩
    dsimp only [φ, ψ, Function.comp_apply, colInv]
    rw [dite_eq_left hx, colInvSub_colFwd c b₀ hxb, e.right_inv hz]
  have hinvR : ∀ᶠ w in 𝓝 (φ z_e), φ (ψ w) = w := by
    rw [hφ_pt]
    have hcolInv_pt : colInv c b₀ z_c = q.proj :=
      congrArg Subtype.val (colInvSub_colFwd c b₀ hsrc_b)
    filter_upwards [hnhds_c, hcolInv_cont.preimage_mem_nhds (by rwa [hcolInv_pt])] with w hw hwe
    dsimp only [φ, ψ, Function.comp_apply]
    have hleft : e.symm (e (colInv c b₀ w)) = colInv c b₀ w := e.left_inv hwe
    have hwcol : colInv c b₀ w ∈ c.collarOpens := (colInvSub c b₀ w).2
    rw [dite_eq_left (by rwa [hleft])]
    have hsub_eq : (⟨e.symm (e (colInv c b₀ w)), by rwa [hleft]⟩ : c.collarOpens) =
        colInvSub c b₀ w := Subtype.ext hleft
    rw [hsub_eq]
    rcases hw.1 with ⟨v, hv⟩
    exact colFwd_colInvSub c b₀ (by rw [← hv]; exact v.2) hw.2
  -- Pointwise identity `colLift ∘ collarFreqScale ∘ cotangentLift φ ψ = intLift` near `(z_e, ξ_e)`.
  have hlift_eq : ∀ᶠ p in 𝓝 (z_e, intCovector c x₀ q),
      colLift c b₀ (collarFreqScale (collarLam c) (cotangentLift φ ψ p)) = intLift c x₀ p := by
    have hU : ∀ᶠ z in 𝓝 z_e,
        z ∈ e.target ∧ φ z ∈ range (𝓡∂ (n + 1)) ∩ colDom c b₀ ∧
        e.symm z ∈ colChartSet c b₀ ∧ 0 < ρ (e.symm z) := by
      have hpos_mem : {y : X | 0 < ρ y} ∈ 𝓝 (e.symm z_e) := by
        rw [e.left_inv hsrc_x]
        exact (isOpen_lt continuous_const ρ.contMDiff.continuous).mem_nhds hpos
      have hφ_cont : ContinuousAt φ z_e := hφ_cd.continuousAt
      filter_upwards [hnhds_e,
        hφ_cont.preimage_mem_nhds (by rwa [hφ_pt]),
        hsymm_cont.preimage_mem_nhds hcolChart_mem,
        hsymm_cont.preimage_mem_nhds hpos_mem] with z hz1 hz2 hz3 hz4
      exact ⟨hz1, hz2, hz3, hz4⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with p
        ⟨hp1, hp2, ⟨hpcol, hpxb⟩, hppos⟩
    have hφ_eq : φ p.1 = colFwd c b₀ ⟨e.symm p.1, hpcol⟩ := by
      dsimp only [φ]
      rw [dite_eq_left hpcol]
    have hsub : colInvSub c b₀ (φ p.1) = ⟨e.symm p.1, hpcol⟩ := by
      rw [hφ_eq]
      exact colInvSub_colFwd c b₀ hpxb
    have hbase : colInv c b₀ (φ p.1) = e.symm p.1 := congrArg Subtype.val hsub
    have hφ0_pos : 0 < (φ p.1) 0 := by
      rw [hφ_eq]
      simpa [colFwd] using hppos
    have hpsi_fderiv : fderiv ℝ ψ (φ p.1) =
        (tr.continuousLinearMapAt ℝ (colInv c b₀ (φ p.1))).comp (colFrame c b₀ (φ p.1)) := by
      have hran_nhds : range (𝓡∂ (n + 1)) ∈ 𝓝 (φ p.1) := by
        have hopen : IsOpen {z : Euc n | 0 < z 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
        exact Filter.mem_of_superset (hopen.mem_nhds hφ0_pos) fun z hz ↦ ⟨⟨z, le_of_lt hz⟩, rfl⟩
      have hcol_mf : HasMFDerivAt 𝓘(ℝ, Euc n) (𝓡∂ (n + 1)) (colInv c b₀) (φ p.1)
          (colFrame c b₀ (φ p.1)) :=
        (hasMFDerivWithinAt_colInv c b₀ hp2).hasMFDerivAt hran_nhds
      have hcol_src : colInv c b₀ (φ p.1) ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
        rw [hbase]
        simpa [e, extChartAt_source] using e.map_target hp1
      have he_mf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) e (colInv c b₀ (φ p.1)) :=
        mdifferentiableAt_extChartAt hcol_src
      have hcomp_mf := (he_mf.hasMFDerivAt.comp (φ p.1) hcol_mf).mfderiv
      rw [mfderiv_eq_fderiv] at hcomp_mf
      have htr_eq : tr.continuousLinearMapAt ℝ (colInv c b₀ (φ p.1)) =
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) e (colInv c b₀ (φ p.1)) :=
        TangentBundle.continuousLinearMapAt_trivializationAt hcol_src
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hu := ContinuousLinearMap.ext_iff.mp hcomp_mf u
      change fderiv ℝ ψ (φ p.1) u =
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) e (colInv c b₀ (φ p.1)) (colFrame c b₀ (φ p.1) u) at hu
      rw [← htr_eq] at hu
      exact hu
    change (⟨colInv c b₀ (φ p.1),
        (colLift c b₀ (collarFreqScale (collarLam c) (cotangentLift φ ψ p))).2⟩ :
        TangentBundle (𝓡∂ (n + 1)) X) = ⟨e.symm p.1, (intLift c x₀ p).2⟩
    refine totalSpace_ext_inner hbase fun v ↦
      (colLift_inner c b₀ hp2.2 _).trans (Eq.trans ?_ (intLift_inner c x₀ hp1 v).symm)
    change ⟪(collarFreqScale (collarLam c) (cotangentLift φ ψ p)).2,
        colFrameInv c b₀ (colInvSub c b₀ (φ p.1))
          (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hbase.symm) v)⟫_ℝ =
      ⟪p.2, tr.continuousLinearMapAt ℝ (e.symm p.1) (bMap c (e.symm p.1) v)⟫_ℝ
    rw [collarFreqScale_snd_inner]
    have hfst_cot : (cotangentLift φ ψ p).1 = colFwd c b₀ (colInvSub c b₀ (φ p.1)) := by
      change φ p.1 = _
      exact (colFwd_colInvSub c b₀ hφ0_pos.le hp2.2).symm
    have hscale : (collarFreqScale (collarLam c)
        ((cotangentLift φ ψ p).1,
          colFrameInv c b₀ (colInvSub c b₀ (φ p.1))
            (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hbase.symm) v))).2 =
        colFrameInv c b₀ (colInvSub c b₀ (φ p.1))
          (bMap c (colInv c b₀ (φ p.1))
            (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hbase.symm) v)) := by
      rw [hfst_cot]
      exact (colFrameInv_bMap c b₀ _).symm
    rw [hscale, cotangentLift_snd_inner, hpsi_fderiv, ContinuousLinearMap.comp_apply,
      colFrame_comp_colFrameInv c b₀ hp2.2]
    have htr_eq : ∀ (z : X) (hz : z = e.symm p.1),
        tr.continuousLinearMapAt ℝ z
          (bMap c z (cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hz.symm) v)) =
        tr.continuousLinearMapAt ℝ (e.symm p.1) (bMap c (e.symm p.1) v) := by
      rintro _ rfl
      rfl
    rw [htr_eq _ hbase]
  have hcot_pt : collarFreqScale (collarLam c) (cotangentLift φ ψ (z_e, intCovector c x₀ q)) =
      (z_c, colCovector c b₀ q) := by
    have hself := hlift_eq.self_of_nhds
    rw [intLift_intCovector c x₀ hsrc_x hpos] at hself
    have h2lift := colLift_colCovector c b₀ hq_col hsrc_b
    have hfst : (collarFreqScale (collarLam c) (cotangentLift φ ψ (z_e, intCovector c x₀ q))).1 =
        z_c := hφ_pt
    refine Prod.ext hfst ?_
    apply ext_inner_right ℝ
    intro w
    have hrecover : ∀ η : Euc n,
        ⟪(colLift c b₀ (z_c, η)).2, colFrame c b₀ z_c w⟫_ℝ = ⟪η, w⟫_ℝ := fun η ↦ by
      rw [colLift_inner c b₀ hz_c_dom, colFrameInv_comp_colFrame c b₀ hz_c_dom]
    have hpair : (z_c, (collarFreqScale (collarLam c)
        (cotangentLift φ ψ (z_e, intCovector c x₀ q))).2) =
        collarFreqScale (collarLam c) (cotangentLift φ ψ (z_e, intCovector c x₀ q)) := by
      rw [← hfst]
    rw [← hrecover _, ← hrecover (colCovector c b₀ q), hpair, hself, h2lift]
  have hη_c : colCovector c b₀ q ≠ 0 :=
    covector_ne_zero_of_lift_eq (colLift_colCovector c b₀ hq_col hsrc_b)
      (by dsimp only [colLift]; simp only [map_zero]; rfl)
  have hS_mem : S ∈ 𝓝 (collarFreqScale (collarLam c)
      (cotangentLift φ ψ (z_e, intCovector c x₀ q))) := by
    rw [hcot_pt]
    exact prod_mem_nhds hnhds_c_ran Filter.univ_mem
  have hA_col : DifferentiableAt ℝ (UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀)
      (collarFreqScale (collarLam c) (cotangentLift φ ψ (z_e, intCovector c x₀ q))) := by
    rw [hcot_pt]
    exact ((contDiffWithinAt_homogExt_comp_colLift c b₀ m₁ f
      ⟨⟨⟨z_c, hz_c_pos.le⟩, rfl⟩, hz_c_dom⟩ hη_c).contDiffAt
      (by rw [← hcot_pt]; exact hS_mem)).differentiableAt (by simp)
  have hB_col : DifferentiableAt ℝ (UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀)
      (collarFreqScale (collarLam c) (cotangentLift φ ψ (z_e, intCovector c x₀ q))) := by
    rw [hcot_pt]
    exact ((contDiffWithinAt_homogExt_comp_colLift c b₀ m₂ g
      ⟨⟨⟨z_c, hz_c_pos.le⟩, rfl⟩, hz_c_dom⟩ hη_c).contDiffAt
      (by rw [← hcot_pt]; exact hS_mem)).differentiableAt (by simp)
  have hscale_diff : DifferentiableAt ℝ (collarFreqScale (collarLam c))
      (cotangentLift φ ψ (z_e, intCovector c x₀ q)) := by
    let r₀ := cotangentLift φ ψ (z_e, intCovector c x₀ q)
    have hlam : DifferentiableAt ℝ (collarLam c) (r₀.1 0) :=
      (contDiff_collarLam c).differentiable (by simp) _
    have hscale_eq : collarFreqScale (collarLam c) = fun r : Euc n × Euc n ↦
        (r.1, (halfSpaceLinearEquiv n).symm
          (collarLam c (r.1 0) * r.2 0, (halfSpaceLinearEquiv n r.2).2)) := rfl
    rw [hscale_eq]
    refine differentiableAt_fst.prodMk ?_
    refine (halfSpaceLinearEquiv n).symm.differentiableAt.comp r₀ ?_
    refine DifferentiableAt.prodMk ?_ ?_
    · exact (hlam.comp r₀ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).differentiableAt.comp
        r₀ differentiableAt_fst)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).differentiableAt.comp r₀
          differentiableAt_snd)
    · exact differentiableAt_snd.comp r₀
        ((halfSpaceLinearEquiv n).differentiableAt.comp r₀ differentiableAt_snd)
  have hA2 : DifferentiableAt ℝ
      ((UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀) ∘ collarFreqScale (collarLam c))
      (cotangentLift φ ψ (z_e, intCovector c x₀ q)) :=
    hA_col.comp _ hscale_diff
  have hB2 : DifferentiableAt ℝ
      ((UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀) ∘ collarFreqScale (collarLam c))
      (cotangentLift φ ψ (z_e, intCovector c x₀ q)) :=
    hB_col.comp _ hscale_diff
  have hsymp := eucPoissonBracket_symp_invariant hφ_cd hψ_cd hinvL hinvR hA2 hB2
  have hlam_diff : DifferentiableAt ℝ (collarLam c)
      ((cotangentLift φ ψ (z_e, intCovector c x₀ q)).1 0) :=
    (contDiff_collarLam c).differentiable (by simp) _
  have hcol_sc := eucPoissonBracket_comp_collarFreqScale hlam_diff hS_mem hA_col hB_col
  have hcongr : eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₀)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₀)
      (z_e, intCovector c x₀ q) =
    eucPoissonBracket
      (((UnitTangentBundle.homogExt m₁ f ∘ colLift c b₀) ∘ collarFreqScale (collarLam c)) ∘
        cotangentLift φ ψ)
      (((UnitTangentBundle.homogExt m₂ g ∘ colLift c b₀) ∘ collarFreqScale (collarLam c)) ∘
        cotangentLift φ ψ)
      (z_e, intCovector c x₀ q) := by
    refine eucPoissonBracket_congr ?_ ?_
    · filter_upwards [hlift_eq] with p hp; simp [hp]
    · filter_upwards [hlift_eq] with p hp; simp [hp]
  dsimp only [colBracket]
  rw [dite_eq_left hq_col]
  change _ = eucPoissonBracket
      (UnitTangentBundle.homogExt m₁ f ∘ intLift c x₀)
      (UnitTangentBundle.homogExt m₂ g ∘ intLift c x₀)
      (z_e, intCovector c x₀ q)
  rw [hcongr, hsymp, hcol_sc, hcot_pt]

end CollarBracket

end Microlocal
