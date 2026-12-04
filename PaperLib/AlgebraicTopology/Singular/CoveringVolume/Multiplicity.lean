module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.SimplicialVolume
public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic

import PaperLib.AlgebraicTopology.Singular.CoveringVolume.LocalTransfer
import PaperLib.AlgebraicTopology.Singular.CoveringVolume.Pullback
import PaperLib.AlgebraicTopology.Singular.HomologySeminorm

/-!
# Proper Mapping-Degree Inequality and Covering Multiplicativity of Simplicial Volume

This file establishes Gromov's mapping-degree inequality, bounded-degree rigidity, fundamental-class
transfer identities, and finite-sheeted covering multiplicativity for the simplicial volume of
compact Hausdorff oriented topological manifolds without boundary:

1. **Proper mapping-degree inequality and bounded-degree rigidity**: for compact Hausdorff oriented
   $n$-manifolds $(M, o)$ and $(N, o')$ with $N$ connected and any continuous map
   $f \colon M \to N$,
   $|\mathrm{deg}_{o, o'}(f)| \cdot \|N\| \le \|M\|$. Consequently, if $M$ is connected and
   $\|M\| > 0$, then $|\mathrm{deg}_{o, o}(f)| \le 1$ for every continuous self-map
   $f \colon M \to M$, and contrapositively any self-map with $|\mathrm{deg}_{o, o}(f)| > 1$ forces
   $\|M\| = 0$.
2. **Fundamental-class transfer**: for a finite-fiber covering map $p \colon M \to N$ between
   compact Hausdorff oriented $n$-manifolds with local index $+1$ everywhere, the singular homology
   transfer sends $[N]_{\mathbb{Z}} \mapsto [M]_{\mathbb{Z}}$ and
   $[N]_{\mathbb{R}} \mapsto [M]_{\mathbb{R}}$.
3. **Finite-sheeted covering multiplicativity**: for any $d$-sheeted covering map $p \colon M \to N$
   between compact Hausdorff oriented $n$-manifolds with local index $+1$ everywhere,
   $\|M\| = d \cdot \|N\|$ for all $d \in \mathbb{N}$. When $M$ is connected,
   $\|M\| = d \cdot \|N\|$ holds for any $d$-sheeted covering map and any orientations $o, o'$.

## Main declarations

* `TauCeti.HomologicalOrientation.abs_degree_mul_simplicialVolume_le`: proper mapping-degree
  inequality $|\mathrm{deg}_{o, o'}(f)| \cdot \|N\| \le \|M\|$.
* `TauCeti.HomologicalOrientation.abs_degree_le_one_of_simplicialVolume_pos`,
  `TauCeti.HomologicalOrientation.simplicialVolume_eq_zero_of_one_lt_abs_degree`, and
  `TauCeti.HomologicalOrientation.simplicialVolume_eq_zero_of_exists_one_lt_abs_degree`:
  bounded-degree rigidity and vanishing under self-maps of absolute degree $> 1$.
* `TauCeti.HomologicalOrientation.homologyMap_singularTransfer_fundamentalClass` and
  `TauCeti.HomologicalOrientation.homologyMap_singularTransfer_realFundamentalClass`: integral and
  real fundamental-class transfer identities $\tau_{p, n}([N]) = [M]$.
* `TauCeti.HomologicalOrientation.simplicialVolume_eq_mul_of_localIndex_eq_one` and
  `TauCeti.HomologicalOrientation.simplicialVolume_eq_mul_of_isCoveringMap`: multiplicativity of
  simplicial volume under $d$-sheeted coverings.
-/

public section

noncomputable section

open CategoryTheory Module Set Topology AlgebraicTopology
open scoped Simplicial

namespace TauCeti.HomologicalOrientation

/-! ### Proper mapping-degree inequality and bounded-degree rigidity -/

section DegreeInequality

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) [CompactSpace M] [CompactSpace N]

/-- **Mapping-degree inequality for simplicial volume**: for compact Hausdorff oriented
`n`-manifolds `(M, o)` and `(N, o')` with `N` connected and any continuous map `f : C(M, N)`,
`|(o.degree o' hE f : ℝ)| * o'.simplicialVolume hF ≤ o.simplicialVolume hE`. -/
theorem abs_degree_mul_simplicialVolume_le [ConnectedSpace N] (f : C(M, N)) :
    |(o.degree o' hE f : ℝ)| * o'.simplicialVolume hF ≤ o.simplicialVolume hE :=
  o.abs_mul_simplicialVolume_le hE o' hF f (o.mapFundamentalClass_eq_degree_smul o' hE hF f)

/-- **Bounded-degree rigidity**: if `M` is a compact connected oriented `n`-manifold with positive
simplicial volume, then every continuous self-map `f : C(M, M)` satisfies
`|o.degree o hE f| ≤ 1`. -/
theorem abs_degree_le_one_of_simplicialVolume_pos [ConnectedSpace M]
    (hpos : 0 < o.simplicialVolume hE) (f : C(M, M)) :
    |o.degree o hE f| ≤ 1 := by
  by_contra! hgt
  have hzero : o.simplicialVolume hE = 0 :=
    o.simplicialVolume_eq_zero_of_one_lt_abs hE f
      (o.mapFundamentalClass_eq_degree_smul o hE hE f) hgt
  linarith

/-- If a compact connected oriented `n`-manifold admits a continuous self-map `f : C(M, M)` of
mapping degree `|deg(f)| > 1`, then its simplicial volume vanishes. -/
theorem simplicialVolume_eq_zero_of_one_lt_abs_degree [ConnectedSpace M] (f : C(M, M))
    (hf : 1 < |o.degree o hE f|) :
    o.simplicialVolume hE = 0 :=
  o.simplicialVolume_eq_zero_of_one_lt_abs hE f
    (o.mapFundamentalClass_eq_degree_smul o hE hE f) hf

/-- Existential form of bounded-degree vanishing: if `∃ f : C(M, M), 1 < |o.degree o hE f|`, then
`o.simplicialVolume hE = 0`. -/
theorem simplicialVolume_eq_zero_of_exists_one_lt_abs_degree [ConnectedSpace M]
    (hf : ∃ f : C(M, M), 1 < |o.degree o hE f|) :
    o.simplicialVolume hE = 0 := by
  obtain ⟨f, hf⟩ := hf
  exact o.simplicialVolume_eq_zero_of_one_lt_abs_degree hE f hf

end DegreeInequality

/-! ### Finite-sheeted covering multiplicativity of simplicial volume -/

section Covering

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ}

/-- For compact Hausdorff oriented `n`-manifolds `(M, o)` and `(N, o')` and a finite-fiber covering
map `p : C(M, N)` whose local index `o.localIndex o' p x` equals `1` at every `x : M`, the integral
singular homology transfer sends `[N]_ℤ` to `[M]_ℤ`. -/
theorem homologyMap_singularTransfer_fundamentalClass [CompactSpace M] [CompactSpace N]
    (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {p : C(M, N)}
    (hp : IsCoveringMap (TopCat.ofHom p)) (hfin : ∀ y : N, Finite ↥((TopCat.ofHom p) ⁻¹' {y}))
    (hind : ∀ x : M, o.localIndex o' p x = 1) :
    (HomologicalComplex.homologyMap
        (hp.singularTransfer hfin (ModuleCat.of ℤ (ULift.{0} ℤ))) n).hom
        (o'.fundamentalClass hF) =
      o.fundamentalClass hE := by
  refine o.eq_fundamentalClass hE fun x ↦ ?_
  obtain ⟨U, hUo, hxU, hpU, htrans⟩ := exists_open_transfer_singularHomologyπ_eq hp hfin x
  rw [singularHomologyToLocalHomology_apply, htrans (o'.fundamentalClass hF)]
  have hN_loc :
      ((TopPair.ofSubset ({p x}ᶜ : Set (TopCat.of N))).singularHomologyπ
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom (o'.fundamentalClass hF) =
      (o' (p x)).val := by
    rw [o'.singularHomologyπ_fundamentalClass hF isCompact_singleton,
      o'.fundamentalClassOn_singleton hF (p x) isCompact_singleton]
  rw [hN_loc]
  have hiso : ∀ z ∈ U, p z = p x → z = x := by
    intro z hz hpz
    have hinj := hpU.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨x, hxU⟩) hpz
    exact congrArg Subtype.val hinj
  have hidx := (o.localIndex_eq_iff o' hF p rfl hUo hxU hiso).1 (hind x)
  rw [one_smul] at hidx
  have hpU_inv :
      (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) hpU ⟨x, hxU⟩ n).inv (o' (p x)).val =
      ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxU⟩ n).symm (o x)).val := by
    apply (ConcreteCategory.bijective_of_isIso
      (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) hpU ⟨x, hxU⟩ n).hom).1
    rw [Iso.inv_hom_id_apply, localHomologyIsoOfIsOpenEmbedding_hom]
    exact hidx.symm
  rw [hpU_inv, ← IsOpenEmbedding.coe_localOrientationEquiv, Equiv.apply_symm_apply]

/-- For compact Hausdorff oriented `n`-manifolds `(M, o)` and `(N, o')` and a finite-fiber covering
map `p : C(M, N)` whose local index `o.localIndex o' p x` equals `1` at every `x : M`, the real
singular homology transfer sends `[N]_ℝ` to `[M]_ℝ`. -/
theorem homologyMap_singularTransfer_realFundamentalClass [CompactSpace M] [CompactSpace N]
    (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {p : C(M, N)}
    (hp : IsCoveringMap (TopCat.ofHom p)) (hfin : ∀ y : N, Finite ↥((TopCat.ofHom p) ⁻¹' {y}))
    (hind : ∀ x : M, o.localIndex o' p x = 1) :
    (HomologicalComplex.homologyMap
        (hp.singularTransfer hfin (ModuleCat.of ℤ ℝ)) n).hom
        (o'.realFundamentalClass hF) =
      o.realFundamentalClass hE := by
  rw [realFundamentalClass_def, realFundamentalClass_def]
  have hhom_nat :=
    congrArg (fun φ :
        (TopCat.toSSet.obj (TopCat.of N)).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟶
        (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℝ) ↦
        HomologicalComplex.homologyMap φ n)
      (hp.singularTransfer_comp_chainComplexFunctor_map hfin intToRealCoeff)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom_nat
  have hnat := congrArg (fun g ↦ g.hom (o'.fundamentalClass hF)) hhom_nat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [o.homologyMap_singularTransfer_fundamentalClass o' hE hF hp hfin hind] at hnat
  exact hnat.symm

/-- **Multiplicativity of simplicial volume under locally orientation-preserving coverings**: for
compact Hausdorff oriented `n`-manifolds `(M, o)` and `(N, o')` and any `d`-sheeted covering map
`p : C(M, N)` (`∀ y, Nat.card (p ⁻¹' {y}) = d`) satisfying `∀ x : M, o.localIndex o' p x = 1`,
`o.simplicialVolume hE = d * o'.simplicialVolume hF` for every `d : ℕ` (including `d = 0` when `M`
is empty and `N` is nonempty). -/
theorem simplicialVolume_eq_mul_of_localIndex_eq_one [CompactSpace M] [CompactSpace N]
    (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {p : C(M, N)}
    (hp : IsCoveringMap (TopCat.ofHom p)) {d : ℕ}
    (hd : ∀ y : N, Nat.card ↥((TopCat.ofHom p) ⁻¹' {y}) = d)
    (hind : ∀ x : M, o.localIndex o' p x = 1) :
    o.simplicialVolume hE = (d : ℝ) * o'.simplicialVolume hF := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [Nat.cast_zero, zero_mul]
    have hempty : IsEmpty M :=
      ⟨fun x ↦ by
        have hclosed : IsClosed ((p : M → N) ⁻¹' {p x}) :=
          isClosed_singleton.preimage p.continuous
        have : CompactSpace ↥((p : M → N) ⁻¹' {p x}) :=
          isCompact_iff_compactSpace.1 hclosed.isCompact
        have : DiscreteTopology ↥((p : M → N) ⁻¹' {p x}) := (hp (p x)).1
        have : Finite ↥((TopCat.ofHom p) ⁻¹' {p x}) :=
          Finite.of_finite_univ (isCompact_univ (X := ↥((p : M → N) ⁻¹' {p x}))).finite_of_discrete
        have : Nonempty ↥((p : M → N) ⁻¹' {p x}) := ⟨⟨x, rfl⟩⟩
        have hpos : 0 < Nat.card ↥((TopCat.ofHom p) ⁻¹' {p x}) := Nat.card_pos
        rw [hd (p x)] at hpos
        exact Nat.lt_irrefl 0 hpos⟩
    have hzero_c :
        ∀ c : ((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℝ)).X n,
          (TopCat.toSSet.obj (TopCat.of M)).chainL1Norm c = 0 := by
      intro c
      have hne : IsEmpty ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) :=
        ⟨fun σ ↦ hempty.false (TauCeti.TopCat.simplexMap σ (SimplexCategory.toTopInitialVertex _))⟩
      rw [SSet.chainL1Norm_def, Finsupp.sum]
      exact Finset.sum_eq_zero fun σ _ ↦ (hne.false σ).elim
    obtain ⟨z, hz⟩ :=
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℤ ℝ)).moduleCat_homologyπ_surjective n (o.realFundamentalClass hE)
    have hle : o.simplicialVolume hE ≤ 0 := by
      rw [simplicialVolume_def]
      exact ((TopCat.toSSet.obj (TopCat.of M)).homologyL1Seminorm_le_chainL1Norm z hz).trans_eq
        (hzero_c _)
    exact le_antisymm hle (o.simplicialVolume_nonneg hE)
  · have hfin : ∀ y : N, Finite ↥((TopCat.ofHom p) ⁻¹' {y}) := fun y ↦
      Nat.finite_of_card_ne_zero (by rw [hd y]; exact hd_pos.ne')
    let βN :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℝ)).obj
          (TopCat.of N) :=
      o'.realFundamentalClass hF
    let βM :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℝ)).obj
          (TopCat.of M) :=
      (HomologicalComplex.homologyMap
        (hp.singularTransfer hfin (ModuleCat.of ℤ ℝ)) n).hom βN
    have htr_vol := hp.singularHomologyL1Seminorm_singularTransfer hfin hd n βN
    have hlhs_def := TopCat.singularHomologyL1Seminorm_def (X := TopCat.of M) βM
    have hrhs_def := TopCat.singularHomologyL1Seminorm_def (X := TopCat.of N) βN
    have htr_sset :
        (TopCat.toSSet.obj (TopCat.of M)).homologyL1Seminorm
          ((HomologicalComplex.homologyMap
            (hp.singularTransfer hfin (ModuleCat.of ℤ ℝ)) n).hom
            (o'.realFundamentalClass hF)) =
        (d : ℝ) * (TopCat.toSSet.obj (TopCat.of N)).homologyL1Seminorm
          (o'.realFundamentalClass hF) :=
      hlhs_def.symm.trans (htr_vol.trans (congrArg ((d : ℝ) * ·) hrhs_def))
    rw [o.homologyMap_singularTransfer_realFundamentalClass o' hE hF hp hfin hind] at htr_sset
    exact (o.simplicialVolume_def hE).trans
      (htr_sset.trans (congrArg ((d : ℝ) * ·) (o'.simplicialVolume_def hF).symm))

/-- **Multiplicativity of simplicial volume under finite-sheeted coverings from a connected
manifold**: when `M` and `N` are compact Hausdorff `n`-manifolds with `M` connected, any
`d`-sheeted covering map `p : C(M, N)` satisfies
`o.simplicialVolume hE = d * o'.simplicialVolume hF` for any homological orientations `o` and
`o'`. -/
theorem simplicialVolume_eq_mul_of_isCoveringMap [CompactSpace M] [CompactSpace N]
    [ConnectedSpace M]
    (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {p : C(M, N)}
    (hp : IsCoveringMap (TopCat.ofHom p)) {d : ℕ}
    (hd : ∀ y : N, Nat.card ↥((TopCat.ofHom p) ⁻¹' {y}) = d) :
    o.simplicialVolume hE = (d : ℝ) * o'.simplicialVolume hF := by
  let oPull : HomologicalOrientation M E n :=
    o'.comapOfIsLocalHomeomorph hp.isLocalHomeomorph (hE.trans hF.symm)
  rw [o.simplicialVolume_eq_of_orientation hE oPull]
  exact oPull.simplicialVolume_eq_mul_of_localIndex_eq_one o' hE hF hp hd
    (localIndex_comapOfIsLocalHomeomorph o' hE hF hp.isLocalHomeomorph)

end Covering

end TauCeti.HomologicalOrientation

end
