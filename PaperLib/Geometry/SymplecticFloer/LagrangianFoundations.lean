module

public import PaperLib.Geometry.SymplecticFloer.ArnoldConjecture
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Geometry.Symplectic.Liouville.Completion
public import TauCeti.Geometry.Symplectic.Liouville.Radial
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Foundations for Lagrangian Floer Intersections (under standard Lean axioms)

This module supplies the proved under standard Lean axioms foundations used by
`PaperLib.Geometry.SymplecticFloer.LagrangianFloer`:

1. **Compactly supported Hamiltonian diffeomorphisms**:
   `TauCeti.SmoothTwoForm.IsCompactlySupportedHamiltonianDiffeomorphism` (with `_def`, `_iff`,
   `.isHamiltonianDiffeomorphism`, `.of_compactSpace`, `.id`, and
   `IsNondegenerate.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact`).
2. **Transverse smooth maps**: `TauCeti.AreTransverseMaps` (`areTransverseMaps_def`,
   `areTransverseMaps_iff`, `areTransverseMaps_of_disjoint`).
3. **Mod-$2$ Betti numbers of closed manifolds**: `TauCeti.bettiNumber_top_zmod_two_eq_one`
   ($b_n(L; \mathbb{Z}/2) = 1$ without orientability), `TauCeti.one_le_totalBettiNumber_zmod_two`,
   and `TauCeti.two_le_totalBettiNumber_zmod_two`.
4. **Radial Liouville completions and compact displacement in $\mathbb{R}^{2n}$**:
   `TauCeti.isLiouvilleCompletion_symplecticForm`,
   `TauCeti.isLiouvilleCompletion_symplecticForm_prod`, and
   `TauCeti.exists_compactlySupportedHamiltonian_displace_compact`.

## Main declarations

- `TauCeti.SmoothTwoForm.IsCompactlySupportedHamiltonianDiffeomorphism` (`_def`, `_iff`,
  `.isHamiltonianDiffeomorphism`, `.of_compactSpace`, `.id`,
  `IsNondegenerate.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact`)
- `TauCeti.AreTransverseMaps` (`areTransverseMaps_def`, `areTransverseMaps_iff`,
  `areTransverseMaps_of_disjoint`)
- `TauCeti.bettiNumber_top_zmod_two_eq_one`, `TauCeti.one_le_totalBettiNumber_zmod_two`,
  `TauCeti.two_le_totalBettiNumber_zmod_two`
- `TauCeti.isLiouvilleCompletion_symplecticForm`,
  `TauCeti.isLiouvilleCompletion_symplecticForm_prod`,
  `TauCeti.exists_compactlySupportedHamiltonian_displace_compact`
-/

public section

noncomputable section

open CategoryTheory Filter Function Limits Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace TauCeti

/-! ### Compactly supported Hamiltonian diffeomorphisms -/

namespace SmoothTwoForm

section CompactlySupportedHamiltonian

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

/-- A map $\varphi : M \to M$ is a **compactly supported Hamiltonian diffeomorphism** with respect
to $\sigma$ if it is the time-$1$ map of a smooth time-dependent Hamiltonian
$H : \mathbb{R} \times M \to \mathbb{R}$ with compact spatial support whose suspended Hamiltonian
vector field is complete. -/
def IsCompactlySupportedHamiltonianDiffeomorphism (σ : SmoothTwoForm I M) (φ : M → M) : Prop :=
  ∃ H : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → H t x = 0) ∧
    IsCompleteVectorField (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ

/-- Definitional expansion of `SmoothTwoForm.IsCompactlySupportedHamiltonianDiffeomorphism`. -/
theorem isCompactlySupportedHamiltonianDiffeomorphism_def (σ : SmoothTwoForm I M) (φ : M → M) :
    σ.IsCompactlySupportedHamiltonianDiffeomorphism φ ↔
      ∃ H : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → H t x = 0) ∧
        IsCompleteVectorField
          (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
        timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ := Iff.rfl

/-- Characterization of `SmoothTwoForm.IsCompactlySupportedHamiltonianDiffeomorphism`. -/
theorem isCompactlySupportedHamiltonianDiffeomorphism_iff {σ : SmoothTwoForm I M} {φ : M → M} :
    σ.IsCompactlySupportedHamiltonianDiffeomorphism φ ↔
      ∃ H : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → H t x = 0) ∧
        IsCompleteVectorField
          (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)) ∧
        timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 = φ := Iff.rfl

/-- Every compactly supported Hamiltonian diffeomorphism is a Hamiltonian diffeomorphism. -/
theorem IsCompactlySupportedHamiltonianDiffeomorphism.isHamiltonianDiffeomorphism
    {σ : SmoothTwoForm I M} {φ : M → M} (hφ : σ.IsCompactlySupportedHamiltonianDiffeomorphism φ) :
    σ.IsHamiltonianDiffeomorphism φ := by
  obtain ⟨H, hH, _, hcomp, rfl⟩ := hφ; exact isHamiltonianDiffeomorphism_iff.2 ⟨H, hH, hcomp, rfl⟩

/-- On a compact manifold, every Hamiltonian diffeomorphism is compactly supported. -/
theorem IsCompactlySupportedHamiltonianDiffeomorphism.of_compactSpace [CompactSpace M]
    {σ : SmoothTwoForm I M} {φ : M → M} (hφ : σ.IsHamiltonianDiffeomorphism φ) :
    σ.IsCompactlySupportedHamiltonianDiffeomorphism φ := by
  obtain ⟨H, hH, hcomp, rfl⟩ := isHamiltonianDiffeomorphism_iff.1 hφ
  exact ⟨H, hH, ⟨Set.univ, isCompact_univ, fun _ _ hx ↦ absurd (Set.mem_univ _) hx⟩, hcomp, rfl⟩

/-- On a finite-dimensional Hausdorff boundaryless manifold with a nondegenerate two-form, the
time-$1$ flow of any smooth time-dependent Hamiltonian vanishing outside a fixed compact set is a
compactly supported Hamiltonian diffeomorphism. -/
theorem IsNondegenerate.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact
    [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → H t x = 0) :
    σ.IsCompactlySupportedHamiltonianDiffeomorphism
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) := by
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)) :=
    hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  have hX0 : ∀ t, ∀ x ∉ K, σ.hamiltonianVectorField (H t) x = 0 := fun t x hx ↦
    σ.hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0) <|
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hsupp t y hy
  exact ⟨H, hH, ⟨K, hK, hsupp⟩, isCompleteVectorField_timeDependentSuspensionField hX hK hX0, rfl⟩

/-- The identity map is a compactly supported Hamiltonian diffeomorphism on any finite-dimensional
Hausdorff boundaryless manifold with a nondegenerate two-form. -/
theorem IsCompactlySupportedHamiltonianDiffeomorphism.id
    [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    σ.IsCompactlySupportedHamiltonianDiffeomorphism id := by
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) :=
    hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  have hid : timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (fun _ ↦ 0)) 0 1 = _root_.id :=
    funext fun _ ↦ timeDependentFlowOf_eq_self_of_forall_eq_zero hX
      (fun _ ↦ by simp [hamiltonianVectorField_const]) 0 1
  exact hid ▸ hσ.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact hH isCompact_empty
    (fun _ _ _ ↦ rfl)

end CompactlySupportedHamiltonian

end SmoothTwoForm

/-! ### Transverse smooth maps -/

section Transversality

variable {E₁ H₁ L₁ E₂ H₂ L₂ E H M : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [TopologicalSpace L₁] [ChartedSpace H₁ L₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [TopologicalSpace L₂] [ChartedSpace H₂ L₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Two maps $\iota_1 : L_1 \to M$ and $\iota_2 : L_2 \to M$ are **transverse** if at every common
image point $\iota_1(x) = \iota_2(y)$, the images of their manifold differentials span the ambient
tangent space $T_{\iota_1(x)} M$. -/
def AreTransverseMaps (J₁ : ModelWithCorners ℝ E₁ H₁) (J₂ : ModelWithCorners ℝ E₂ H₂)
    (I : ModelWithCorners ℝ E H) (ι₁ : L₁ → M) (ι₂ : L₂ → M) : Prop :=
  ∀ x y, ι₁ x = ι₂ y →
    (mfderiv J₁ I ι₁ x).range ⊔ (mfderiv J₂ I ι₂ y).range = (⊤ : Submodule ℝ E)

/-- Definitional expansion of `TauCeti.AreTransverseMaps`. -/
theorem areTransverseMaps_def (J₁ : ModelWithCorners ℝ E₁ H₁) (J₂ : ModelWithCorners ℝ E₂ H₂)
    (I : ModelWithCorners ℝ E H) (ι₁ : L₁ → M) (ι₂ : L₂ → M) :
    AreTransverseMaps J₁ J₂ I ι₁ ι₂ ↔
      ∀ x y, ι₁ x = ι₂ y →
        (mfderiv J₁ I ι₁ x).range ⊔ (mfderiv J₂ I ι₂ y).range = (⊤ : Submodule ℝ E) := Iff.rfl

/-- Characterization of `TauCeti.AreTransverseMaps`. -/
theorem areTransverseMaps_iff {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
    {I : ModelWithCorners ℝ E H} {ι₁ : L₁ → M} {ι₂ : L₂ → M} :
    AreTransverseMaps J₁ J₂ I ι₁ ι₂ ↔
      ∀ x y, ι₁ x = ι₂ y →
        (mfderiv J₁ I ι₁ x).range ⊔ (mfderiv J₂ I ι₂ y).range = (⊤ : Submodule ℝ E) := Iff.rfl

/-- Two maps with disjoint ranges are vacuously transverse. -/
theorem areTransverseMaps_of_disjoint {J₁ : ModelWithCorners ℝ E₁ H₁}
    {J₂ : ModelWithCorners ℝ E₂ H₂} {I : ModelWithCorners ℝ E H} {ι₁ : L₁ → M} {ι₂ : L₂ → M}
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) :
    AreTransverseMaps J₁ J₂ I ι₁ ι₂ := fun x y hxy ↦
  False.elim (Set.disjoint_left.1 hdisj ⟨x, rfl⟩ ⟨y, hxy.symm⟩)

end Transversality

/-! ### Mod-$2$ Betti numbers of closed manifolds -/

section ZModTwoBetti

private theorem zmod_two_linearEquiv_eq_id (e : ZMod 2 ≃ₗ[ZMod 2] ZMod 2) (a : ZMod 2) :
    e a = a := by
  have h1ne : e 1 ≠ 0 := fun h0 ↦ one_ne_zero (e.injective (h0.trans (map_zero e).symm))
  have h1 : e 1 = 1 := ((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (e 1)).resolve_left h1ne
  have ha : e a = a • e 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul e a (1 : ZMod 2)
  rw [ha, h1, smul_eq_mul, mul_one]

private theorem zmod_two_moduleCat_iso_eq_id
    {X : ModuleCat.{0} (ZMod 2)} (iso : X ≅ ModuleCat.of (ZMod 2) (ZMod 2))
    (u : X ≅ X) (z : X) : u.hom z = z := by
  let e : ModuleCat.of (ZMod 2) (ZMod 2) ≅ ModuleCat.of (ZMod 2) (ZMod 2) :=
    iso.symm ≪≫ u ≪≫ iso
  have h1 := zmod_two_linearEquiv_eq_id e.toLinearEquiv (iso.hom z)
  have h2 : e.toLinearEquiv (iso.hom z) = iso.hom (u.hom z) := by
    change (u.hom ≫ iso.hom) (iso.inv (iso.hom z)) = iso.hom (u.hom z)
    rw [ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply iso.hom iso.inv,
      iso.hom_inv_id]; rfl
  exact ((ConcreteCategory.isIso_iff_bijective iso.hom).1 inferInstance).1 (h2.symm.trans h1)

section ManifoldBetti

variable {E' H' : Type*} {L : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace L] [ChartedSpace H' L]

include J

@[instance_reducible]
private def boundarylessFinChartedSpace [FiniteDimensional ℝ E'] {n : ℕ}
    (hn : Module.finrank ℝ E' = n) :
    ChartedSpace (Fin n → ℝ) (BoundarylessModel J L) :=
  let e : E' ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofFinrankEq E' (Fin n → ℝ) (by simp [hn])).toContinuousLinearEquiv
  { atlas := (fun c : OpenPartialHomeomorph (BoundarylessModel J L) E' ↦
      c.trans e.toHomeomorph.toOpenPartialHomeomorph) '' atlas E' (BoundarylessModel J L)
    chartAt := fun x ↦ (chartAt E' x).trans e.toHomeomorph.toOpenPartialHomeomorph
    mem_chart_source := fun x ↦ by simp [mem_chart_source]
    chart_mem_atlas := fun x ↦ ⟨chartAt E' x, chart_mem_atlas E' x, rfl⟩ }

/-- **Top mod-$2$ Betti number of a closed connected manifold.** For every compact connected
Hausdorff boundaryless $n$-manifold $L$ modelled on a real normed space $E'$ of dimension $n$,
$b_n(L; \mathbb{Z}/2) = 1$. -/
theorem bettiNumber_top_zmod_two_eq_one [FiniteDimensional ℝ E'] [T2Space L] [CompactSpace L]
    [ConnectedSpace L] {n : ℕ} (hn : Module.finrank ℝ E' = n) :
    bettiNumber (ZMod 2) L n = 1 := by
  let M' := BoundarylessModel J L
  let hhomeo : L ≃ₜ M' := BoundarylessModel.homeomorph J L
  have _ : T2Space M' := hhomeo.t2Space
  have _ : CompactSpace M' := hhomeo.compactSpace
  have _ : ConnectedSpace M' := hhomeo.surjective.connectedSpace hhomeo.continuous
  let _ : ChartedSpace (Fin n → ℝ) M' := boundarylessFinChartedSpace (J := J) hn
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  obtain ⟨x⟩ := (inferInstance : Nonempty M')
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let eLoc : localHomology N ({x} : Set M') n ≅ N :=
    (hfin ▸ singularHomologyComplSingletonFinrankIso N (chartAt (Fin n → ℝ) x)
      (mem_chart_source (Fin n → ℝ) x) : localHomology N ({x} : Set M') n ≅ N)
  have hbij : Function.Bijective ((localHomologySystemCone N M' (Fin n → ℝ) n).π.app (.mk x)) := by
    refine ⟨localHomologySystemCone_π_app_injective N hfin (.mk x), fun z ↦ ?_⟩
    refine (mem_range_localHomologySystemCone_π_app_iff N hfin (.mk x) z).2 fun g ↦ ?_
    exact zmod_two_moduleCat_iso_eq_id eLoc
      ((localHomologySystem N M' (Fin n → ℝ) n).mapIso (asIso g)) z
  have hIsoCone : IsIso ((localHomologySystemCone N M' (Fin n → ℝ) n).π.app (.mk x)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  let P := TopPair.ofSubset ((Set.univ : Set M')ᶜ : Set (TopCat.of M'))
  have hEmpty : IsEmpty P.snd := by
    simp only [P, compl_univ]; exact inferInstanceAs (IsEmpty (∅ : Set M'))
  have hDim : (TopPair.toSSetPair.obj P).left.HasDimensionLT 0 :=
    @TopPair.hasDimensionLT_toSSetPair_left_of_isEmpty P hEmpty
  have : IsIso (P.singularChainComplexπ N) := @SSetPair.isIso_chainComplexπ _ _ _ _ _ _ hDim
  have hIsoπ : IsIso (P.singularHomologyπ N n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ) n).map_isIso
      (P.singularChainComplexπ N)
  let eπ : (TopCat.toSSet.obj (TopCat.of M')).homology N n ≅
      localHomology N (Set.univ : Set M') n := @asIso _ _ _ _ _ hIsoπ
  let eTop : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj N).obj
      (TopCat.of M') ≅ N := eπ ≪≫ @asIso _ _ _ _ _ hIsoCone ≪≫ eLoc
  rw [hhomeo.toHomotopyEquiv.bettiNumber_eq (ZMod 2) n, bettiNumber_def,
    eTop.toLinearEquiv.finrank_eq]
  exact Module.finrank_self (ZMod 2)

/-- For every nonempty compact boundaryless manifold $L$ and every degree bound $n$, the total
mod-$2$ Betti number satisfies $1 \le \sum_{i = 0}^{n} b_i(L; \mathbb{Z}/2)$ (via $b_0 \ge 1$,
without assuming connectedness). -/
theorem one_le_totalBettiNumber_zmod_two [CompactSpace L] [Nonempty L] (n : ℕ) :
    1 ≤ totalBettiNumber (ZMod 2) L n := by
  classical
  refine le_trans ?_ (bettiNumber_le_totalBettiNumber (ZMod 2) L (Nat.zero_le n))
  let M' := BoundarylessModel J L
  let hhomeo : L ≃ₜ M' := BoundarylessModel.homeomorph J L
  have _ : CompactSpace M' := hhomeo.compactSpace
  have _ : Nonempty M' := Nonempty.map hhomeo ‹Nonempty L›
  have _ : LocallyPathConnectedSpace M' := ChartedSpace.locallyPathConnectedSpace E' M'
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : M' ↦ pathComponent x)
    (fun x ↦ IsOpen.pathComponent x) fun y _ ↦ mem_iUnion.2 ⟨y, mem_pathComponent_self y⟩
  have hsurj : Function.Surjective (fun x : F ↦ (Quotient.mk _ x.1 : ZerothHomotopy M')) := by
    intro q; obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hF (mem_univ y))
    exact ⟨⟨x, hx⟩, Quotient.sound hxy⟩
  have _ : Finite (ZerothHomotopy M') := Finite.of_surjective _ hsurj
  let _ : Fintype (ZerothHomotopy M') := Fintype.ofFinite _
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let eDir : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj N).obj
      (TopCat.of M') ≃ₗ[ZMod 2] DirectSum (ZerothHomotopy M') (fun _ ↦ ZMod 2) :=
    ((TopCat.of M').singularHomology₀Iso N ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  rw [hhomeo.toHomotopyEquiv.bettiNumber_eq (ZMod 2) 0, bettiNumber_def, eDir.finrank_eq,
    Module.finrank_directSum]
  simp only [Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one]
  exact Fintype.card_pos

/-- For every compact connected Hausdorff boundaryless $n$-manifold $L$ with $n \ge 1$, the total
mod-$2$ Betti number satisfies $2 \le \sum_{i = 0}^{n} b_i(L; \mathbb{Z}/2)$ (combining
$b_0 \ge 1$ and $b_n = 1$). -/
theorem two_le_totalBettiNumber_zmod_two [FiniteDimensional ℝ E'] [T2Space L] [CompactSpace L]
    [ConnectedSpace L] {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank ℝ E' = n) :
    2 ≤ totalBettiNumber (ZMod 2) L n := by
  have hb0 : 1 ≤ bettiNumber (ZMod 2) L 0 := by
    simpa [totalBettiNumber_zero] using one_le_totalBettiNumber_zmod_two (J := J) (L := L) 0
  have hbn : bettiNumber (ZMod 2) L n = 1 := bettiNumber_top_zmod_two_eq_one (J := J) hn
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi; rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_singleton.1 hi]; exact Finset.mem_range.2 (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ bettiNumber (ZMod 2) L i) hsub
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ n), ← totalBettiNumber_def] at hsum
  omega

end ManifoldBetti

end ZModTwoBetti

/-! ### Radial Liouville completions and compact Hamiltonian displacement -/

section EuclideanLiouville

private theorem radialField_complete_and_flow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    let Z : (x : V) → TangentSpace 𝓘(ℝ, V) x := fun x ↦ (2⁻¹ : ℝ) • x
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ (T% Z) ∧
    IsCompleteVectorField (I := 𝓘(ℝ, V)) Z ∧
    ∀ (t : ℝ) (x : V), flowOf (I := 𝓘(ℝ, V)) Z t x = Real.exp (t / 2) • x := by
  intro Z
  have hZ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ (T% Z) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.smul contDiff_id)
  have hcurve (x : V) : IsMIntegralCurve (I := 𝓘(ℝ, V)) (fun t : ℝ ↦ Real.exp (t / 2) • x) Z := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2) • x) ((2⁻¹ : ℝ) • (Real.exp (t / 2) • x))
        t := by simpa [smul_smul, mul_comm, one_div] using h1.smul_const x
    exact h2.hasFDerivAt.hasMFDerivAt
  have hcomp : IsCompleteVectorField Z := by
    rw [isCompleteVectorField_iff_exists_isMIntegralCurve (hZ.of_le (by simp))]
    exact fun x ↦ ⟨fun t ↦ Real.exp (t / 2) • x, by simp, hcurve x⟩
  refine ⟨hZ, hcomp, fun t x ↦ ?_⟩
  simpa using flowOf_eq_of_isMIntegralCurve (hZ.of_le (by simp)) (hcurve x) t

/-- **Radial Liouville completion of a symplectic inner product space.** For any finite-dimensional
real inner product space $V$ with a linear symplectic form $\sigma$,
$(V, \sigma, \lambda_{\mathrm{rad}})$ is a Liouville completion of the closed unit ball
$\overline{B}(0, 1)$. -/
theorem isLiouvilleCompletion_symplecticForm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (σ : SymplecticForm V) :
    IsLiouvilleCompletion σ.constSmooth σ.radialPrimitive (Metric.closedBall (0 : V) 1) := by
  let Z : (x : V) → TangentSpace 𝓘(ℝ, V) x := fun x ↦ (2⁻¹ : ℝ) • x
  obtain ⟨hZ, hcomp, hflow⟩ := radialField_complete_and_flow (V := V)
  have hnd : σ.constSmooth.IsNondegenerate :=
    (SymplecticForm.isSymplectic_constSmooth σ).isNondegenerate
  have hball : Metric.closedBall (0 : V) 1 = {x : V | ‖x‖ ^ 2 ≤ 1} := by
    ext x; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  refine ⟨⟨hnd, σ.mextDeriv_radialPrimitive, isCompact_closedBall 0 1,
      by simp [ModelWithCorners.interior_eq_univ], Z, hZ, σ.constSmooth_interior_two_inv_smul,
      fun x : V ↦ ‖x‖ ^ 2, 1, continuous_norm.pow 2, hball, fun x hx ↦ ?_⟩,
    Z, σ.constSmooth_interior_two_inv_smul, hcomp, fun x ↦ ?_⟩
  · refine ⟨(contDiff_norm_sq ℝ).contMDiff.contMDiffAt, ?_⟩
    rw [mvfderiv_eq_fderiv_apply, fderiv_norm_sq_apply]
    simp only [Z, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      inner_smul_right, real_inner_self_eq_norm_sq, hx]; norm_num
  · refine ⟨-2 * Real.log (‖x‖ + 1), ?_⟩
    have hpos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
    rw [hflow, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), show (-2 * Real.log (‖x‖ + 1)) / 2 = -Real.log (‖x‖ + 1) by ring,
      Real.exp_neg, Real.exp_log hpos, inv_mul_le_iff₀ hpos, mul_one]; linarith

/-- **Radial Liouville completion of a product of symplectic inner product spaces.** For any
finite-dimensional real inner product spaces $V_1, V_2$ and any linear symplectic form $\sigma$ on
$V_1 \times V_2$, $(V_1 \times V_2, \sigma, \lambda_{\mathrm{rad}})$ is a Liouville completion of
the Euclidean unit ball $\{x \mid \|x_1\|^2 + \|x_2\|^2 \le 1\}$. -/
theorem isLiouvilleCompletion_symplecticForm_prod {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (σ : SymplecticForm (V₁ × V₂)) :
    IsLiouvilleCompletion σ.constSmooth σ.radialPrimitive
      {x : V₁ × V₂ | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 1} := by
  let Z : (x : V₁ × V₂) → TangentSpace 𝓘(ℝ, V₁ × V₂) x := fun x ↦ (2⁻¹ : ℝ) • x
  obtain ⟨hZ, hcomp, hflow⟩ := radialField_complete_and_flow (V := V₁ × V₂)
  have hnd : σ.constSmooth.IsNondegenerate :=
    (SymplecticForm.isSymplectic_constSmooth σ).isNondegenerate
  have hW_cpt : IsCompact {x : V₁ × V₂ | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 1} := by
    refine (isCompact_closedBall (0 : V₁ × V₂) 1).of_isClosed_subset
      (isClosed_le (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const) fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2‖])
      (by nlinarith [norm_nonneg x.2, sq_nonneg ‖x.1‖])
  refine ⟨⟨hnd, σ.mextDeriv_radialPrimitive, hW_cpt, by simp [ModelWithCorners.interior_eq_univ],
      Z, hZ, σ.constSmooth_interior_two_inv_smul, fun x : V₁ × V₂ ↦ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2, 1,
      ((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2), rfl, fun x hx ↦ ?_⟩,
    Z, σ.constSmooth_interior_two_inv_smul, hcomp, fun x ↦ ?_⟩
  · refine ⟨(((contDiff_norm_sq ℝ).comp contDiff_fst).add
        ((contDiff_norm_sq ℝ).comp contDiff_snd)).contMDiff.contMDiffAt, ?_⟩
    have hfd := ((hasStrictFDerivAt_norm_sq x.1).hasFDerivAt.comp x hasFDerivAt_fst).add
      ((hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.comp x hasFDerivAt_snd)
    rw [mvfderiv_eq_fderiv_apply, show fderiv ℝ (fun y : V₁ × V₂ ↦ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) x =
      _ from hfd.fderiv]
    change (2 : ℕ) • ⟪x.1, (2⁻¹ : ℝ) • x.1⟫_ℝ + (2 : ℕ) • ⟪x.2, (2⁻¹ : ℝ) • x.2⟫_ℝ > 0
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, nsmul_eq_mul, nsmul_eq_mul]
    norm_num; linarith
  · refine ⟨-2 * Real.log (‖x.1‖ + ‖x.2‖ + 1), ?_⟩
    have hpos : 0 < ‖x.1‖ + ‖x.2‖ + 1 := by linarith [norm_nonneg x.1, norm_nonneg x.2]
    have hexp : Real.exp ((-2 * Real.log (‖x.1‖ + ‖x.2‖ + 1)) / 2) = (‖x.1‖ + ‖x.2‖ + 1)⁻¹ := by
      rw [show (-2 * Real.log (‖x.1‖ + ‖x.2‖ + 1)) / 2 = -Real.log (‖x.1‖ + ‖x.2‖ + 1) by ring,
        Real.exp_neg, Real.exp_log hpos]
    rw [hflow, Set.mem_ofPred_eq]
    change ‖Real.exp ((-2 * Real.log (‖x.1‖ + ‖x.2‖ + 1)) / 2) • x.1‖ ^ 2 +
      ‖Real.exp ((-2 * Real.log (‖x.1‖ + ‖x.2‖ + 1)) / 2) • x.2‖ ^ 2 ≤ 1
    rw [hexp, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    have hinv : (‖x.1‖ + ‖x.2‖ + 1)⁻¹ * ‖x.1‖ + (‖x.1‖ + ‖x.2‖ + 1)⁻¹ * ‖x.2‖ ≤ 1 := by
      rw [← mul_add, inv_mul_le_iff₀ hpos, mul_one]; linarith
    nlinarith [mul_nonneg (inv_nonneg.2 hpos.le) (norm_nonneg x.1),
      mul_nonneg (inv_nonneg.2 hpos.le) (norm_nonneg x.2)]

/-- **Compact Hamiltonian displacement in $\mathbb{R}^{2n}$.** For every $n \ge 1$ and every compact
subset $K \subseteq \mathbb{R}^n \times \mathbb{R}^n$, there exists a compactly supported
Hamiltonian diffeomorphism $\varphi$ of $(\mathbb{R}^n \times \mathbb{R}^n, \omega_{\mathrm{std}})$
that displaces $K$ from itself: $K \cap \varphi(K) = \emptyset$. -/
theorem exists_compactlySupportedHamiltonian_displace_compact {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃ φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      SmoothTwoForm.IsCompactlySupportedHamiltonianDiffeomorphism
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth φ ∧
      Disjoint K (φ '' K) := by
  let E := EuclideanSpace ℝ (Fin n); let σ₀ := stdSymplecticForm (V := E); let σ := σ₀.constSmooth
  have hnd : σ.IsNondegenerate := (SymplecticForm.isSymplectic_constSmooth σ₀).isNondegenerate
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : E × E)
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hKR : ∀ x ∈ K, ‖x‖ < R := fun x hx ↦
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hKR₀ hx) (le_max_left R₀ 1)
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
  let b : ContDiffBump (0 : E × E) := ⟨5 * R, 6 * R, by linarith, by linarith⟩
  let L₀ : (E × E) →L[ℝ] ℝ := (innerSL ℝ ((3 * R) • e₀)).comp (ContinuousLinearMap.snd ℝ E E)
  let H₀ : E × E → ℝ := fun x ↦ L₀ x; let H : E × E → ℝ := fun x ↦ b x * H₀ x
  have hXH₀ (x : E × E) : σ.hamiltonianVectorField H₀ x = ((3 * R) • e₀, 0) := by
    rw [SymplecticForm.hamiltonianVectorField_constSmooth]
    have hfd : HasFDerivAt H₀ ((innerSL ℝ (0 : E)).coprod (innerSL ℝ ((3 * R) • e₀))) x :=
      L₀.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [L₀])
    have h := stdSymplecticForm_hamiltonianVectorField hfd; rw [neg_zero] at h; exact h
  have hH_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × E)) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) (x : E × E) ↦ H x) :=
    (b.contDiff.mul L₀.contDiff).contMDiff.comp contMDiff_snd
  have hH_supp : ∀ (t : ℝ) (x : E × E), x ∉ Metric.closedBall (0 : E × E) (6 * R) → H x = 0 :=
    fun _ x hx ↦ by
      simp [H, b.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hx; exact hx.le)]
  let φ := timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField H) 0 1
  have hφ_ham : σ.IsCompactlySupportedHamiltonianDiffeomorphism φ :=
    hnd.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact hH_smooth
      (isCompact_closedBall (0 : E × E) (6 * R)) hH_supp
  have hX_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E × E).tangent 1
      (fun p : ℝ × E × E ↦ (⟨p.2, σ.hamiltonianVectorField H p.2⟩ :
        TangentBundle 𝓘(ℝ, E × E) (E × E))) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH_smooth.of_le (by simp))
  have hXH_eq (y : E × E) (hy : y ∈ Metric.ball (0 : E × E) (5 * R)) :
      σ.hamiltonianVectorField H y = ((3 * R) • e₀, 0) := by
    have hev : H =ᶠ[𝓝 y] H₀ := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
      fun z hz ↦ by simp [H, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    exact (hev.hamiltonianVectorField_eq σ).trans (hXH₀ y)
  have hφ_on (x : E × E) (hx : x ∈ K) : φ x = (x.1 + (3 * R) • e₀, x.2) := by
    let γ : ℝ → E × E := fun s ↦ (x.1 + (s * (3 * R)) • e₀, x.2)
    have hγ_ode (u : ℝ) (hu : u ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E) γ u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H (γ u))) := by
      have hball_u : γ u ∈ Metric.ball (0 : E × E) (5 * R) := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
        have hxR : ‖x.1‖ < R ∧ ‖x.2‖ < R := max_lt_iff.1 (by simpa [Prod.norm_def] using hKR x hx)
        have hu_abs : |u| < 5 / 4 := abs_lt.2 ⟨by linarith [hu.1], hu.2⟩
        have h1 : ‖x.1 + (u * (3 * R)) • e₀‖ < 5 * R := by
          have hsm : ‖(u * (3 * R)) • e₀‖ = |u| * (3 * R) := by
            rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by linarith : 0 < 3 * R)]
          nlinarith [norm_add_le x.1 ((u * (3 * R)) • e₀)]
        exact max_lt h1 (by linarith [hxR.2])
      rw [hXH_eq (γ u) hball_u]
      have h1 : HasDerivAt (fun s : ℝ ↦ x.1 + (s * (3 * R)) • e₀) ((3 * R) • e₀) u := by
        simpa using (((hasDerivAt_id u).mul_const (3 * R)).smul_const e₀).const_add x.1
      exact (h1.hasFDerivAt.prodMk (hasDerivAt_const u x.2).hasFDerivAt).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    simpa [φ, γ] using timeDependentFlowOf_eq_of_hasMFDerivAt hX_smooth (s := 0) (t := 1)
      (a := -1 / 4) (b := 5 / 4) hγ_ode ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨φ, hφ_ham, Set.disjoint_left.2 fun y hyK hyimg ↦ ?_⟩
  obtain ⟨x, hxK, rfl⟩ := hyimg; rw [hφ_on x hxK] at hyK
  have hx1 : ‖x.1‖ < R := (max_lt_iff.1 (by simpa [Prod.norm_def] using hKR x hxK)).1
  have hy1 : ‖x.1 + (3 * R) • e₀‖ < R :=
    (max_lt_iff.1 (by simpa [Prod.norm_def] using hKR _ hyK)).1
  have hnorm : ‖(3 * R) • e₀‖ = 3 * R := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 3 * R)]
  have htri : ‖(3 * R) • e₀‖ ≤ ‖x.1 + (3 * R) • e₀‖ + ‖x.1‖ :=
    calc ‖(3 * R) • e₀‖ = ‖(x.1 + (3 * R) • e₀) - x.1‖ := by abel_nf
      _ ≤ ‖x.1 + (3 * R) • e₀‖ + ‖x.1‖ := norm_sub_le _ _
  linarith

end EuclideanLiouville

end TauCeti

end
