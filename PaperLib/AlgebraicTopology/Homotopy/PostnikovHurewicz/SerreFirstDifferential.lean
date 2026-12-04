/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreCellBoundary
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

/-!
# First Differential and E²-Page Identification of the Serre Spectral Sequence

This module assembles the local radial trivializations (`SerreLocalTriv`) and boundary probe
formula (`SerreCellBoundary`) with the tensored cellular chain complex
(`SerreCellularCoeff`) and mapping-path Hurewicz replacement (`SerreMappingPath`) to identify
the `E¹`-page rows and `E²`-page of the homological Serre spectral sequence of any Serre fibration
over a simply connected base:

1. **`serreFirstPageRow` & `serreFirstPageRowHomologyIsoSecondPage`**:
   for a Serre fibration `p : E ⟶ B` over a CW complex `B`, the `q`-th row `k ↦ E¹_{k, q}` of the
   first page forms a chain complex whose `k`-th homology is `E²_{k, q}`.
2. **`serreFirstPageRowIsoCellularChainComplexOfLifting`**:
   for a Hurewicz fibration with lifting function `Λ` over a simply connected CW complex `B`,
   the `q`-th row of `E¹` is isomorphic as a chain complex to the cellular chain complex
   `C_*(B; H_q(p⁻¹(b₀); R))`.
3. **`serreSecondPageIsoSingularHomology`**:
   for any Serre fibration `p : E ⟶ B` over a simply connected CW complex `B` and commutative ring
   `R`, `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))`.
4. **`arbitraryBaseSerreSecondPageIsoSingularHomology`**:
   for any Serre fibration `p : E ⟶ B` over an arbitrary simply connected space `B` (without CW or
   Hausdorff hypotheses) and commutative ring `R`, `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2, 4.1, and 5.1.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology Set Topology
  Topology.RelCWComplex

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section FirstPageRow

variable {E B : TopCat.{u}} [T2Space B] [CWComplex (univ : Set B)]

/-- The `q`-th row `k ↦ E¹_{k, q}` of the first page of the Serre spectral sequence of `p` over
a CW complex `B`, assembled as a chain complex indexed by `ℕ`. -/
def serreFirstPageRow (p : E ⟶ B) (R : Type u) [CommRing R] (q : ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X k := ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).X
    (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
  d i j := ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).d
    (1 - (q : ℤ) - 2 * (i : ℤ), (i : ℤ) - 1) (1 - (q : ℤ) - 2 * (j : ℤ), (j : ℤ) - 1)
  shape i j h :=
    ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).shape _ _ (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
      intro h'
      apply h
      change j + 1 = i
      omega)
  d_comp_d' i j k _ _ :=
    ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).d_comp_d _ _ _

@[simp]
theorem serreFirstPageRow_X (p : E ⟶ B) (R : Type u) [CommRing R] (q k : ℕ) :
    (serreFirstPageRow p R q).X k =
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).X
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) :=
  (rfl)

theorem serreFirstPageRow_d (p : E ⟶ B) (R : Type u) [CommRing R] (q i j : ℕ) :
    (serreFirstPageRow p R q).d i j =
      eqToHom (serreFirstPageRow_X p R q i) ≫
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).d
        (1 - (q : ℤ) - 2 * (i : ℤ), (i : ℤ) - 1) (1 - (q : ℤ) - 2 * (j : ℤ), (j : ℤ) - 1) ≫
      eqToHom (serreFirstPageRow_X p R q j).symm := by
  change ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).d _ _ =
    𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem complex_d_congr {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex C c) {i i' j j' : ι}
    (hi : i = i') (hj : j = j') :
    K.d i j = eqToHom (congrArg K.X hi) ≫ K.d i' j' ≫ eqToHom (congrArg K.X hj.symm) := by
  subst hi hj
  simp

private theorem isZero_serreSpectralSequence_page_two_X_of_snd_lt_neg_one (p : E ⟶ B)
    (R : Type u) [CommRing R] (pq : ℤ × ℤ) (h : pq.2 < -1) :
    IsZero (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).X pq) := by
  rcases lt_or_ge 0 (pq.1 + pq.2) with hpos | hneg
  · exact TauCeti.isZero_filteredSpaceSpectralSequence_page_two_X _ _ pq hpos
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(pq.1 + pq.2))
    have hq : TauCeti.preimageSkeleton (univ : Set B) p pq.2 = ∅ :=
      TauCeti.preimageSkeleton_eq_empty p (by omega)
    have hq1 : TauCeti.preimageSkeleton (univ : Set B) p (pq.2 + 1) = ∅ :=
      TauCeti.preimageSkeleton_eq_empty p (by omega)
    have hz : IsZero ((TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B))
        p (Int.le_add_one le_rfl : pq.2 ≤ pq.2 + 1))).singularHomology (ModuleCat.of R R) n) :=
      (TopPair.isZero_singularHomology_ofInclusion_congr (ModuleCat.of R R) _
        (subset_refl (∅ : Set E)) hq1 hq n).2
        (TopPair.isZero_singularHomology_ofInclusion_self (ModuleCat.of R R) ∅ n)
    exact hz.of_iso (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
      (TauCeti.monotone_preimageSkeleton p) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n (by omega))

private def shortComplexHomologyIsoCokernel {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex C) (hg : S.g = 0) : S.homology ≅ cokernel S.f :=
  S.homologyIsoKernelDesc ≪≫
    kernelIsoOfEq (by
      rw [← cancel_epi (cokernel.π S.f), cokernel.π_desc, hg, comp_zero]) ≪≫
    kernelZeroIsoSource

private def cokernelIsoOfEq {C : Type*} [Category* C] [Abelian C]
    {X₁ X₁' X₂ X₂' : C} (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (f : X₁ ⟶ X₂) (f' : X₁' ⟶ X₂')
    (h : e₁.hom ≫ f' = f ≫ e₂.hom) :
    cokernel f ≅ cokernel f' where
  hom := cokernel.desc f (e₂.hom ≫ cokernel.π f')
    (by rw [← Category.assoc, ← h, Category.assoc, cokernel.condition, comp_zero])
  inv := cokernel.desc f' (e₂.inv ≫ cokernel.π f) (by
    have h' : f' ≫ e₂.inv = e₁.inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h', Category.assoc, cokernel.condition, comp_zero])
  hom_inv_id := by
    rw [← cancel_epi (cokernel.π f)]
    simp
  inv_hom_id := by
    rw [← cancel_epi (cokernel.π f')]
    simp

/-- **Homology of the first-page row is the `E²`-page.** For every `k, q : ℕ`, the `k`-th
homology of `serreFirstPageRow p R q` is isomorphic to `E²_{k, q}`, i.e. the object at
`(1 - q - 2k, k - 1)` on page `3` of `TauCeti.TopCat.serreSpectralSequence`. -/
def serreFirstPageRowHomologyIsoSecondPage (p : E ⟶ B) (R : Type u) [CommRing R] (q k : ℕ) :
    (serreFirstPageRow p R q).homology k ≅
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3).X
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) := by
  let E₂ := (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2
  let pq : ℤ × ℤ := (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
  refine ?_ ≪≫ (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).iso 2 3 pq rfl le_rfl
  cases k with
  | zero =>
    have hprevR : (ComplexShape.down ℕ).prev 0 = 1 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    have hprevE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq = (1 - (q : ℤ) - 2, 0) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev_eq' (by
        simp [pq, ComplexShape.up'])
    have hnextE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq = (3 - (q : ℤ), -2) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next_eq' (by
        simp [pq, ComplexShape.up']
        omega)
    have hgR : ((serreFirstPageRow p R q).sc 0).g = 0 :=
      (serreFirstPageRow p R q).shape 0 _ (fun h ↦ by
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
        omega)
    have hz : IsZero (E₂.X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq)) := by
      rw [hnextE]
      exact isZero_serreSpectralSequence_page_two_X_of_snd_lt_neg_one p R (3 - (q : ℤ), -2)
        (by omega)
    have hgE : (E₂.sc pq).g = 0 := hz.eq_of_tgt _ _
    have hX1 : ((serreFirstPageRow p R q).sc 0).X₁ = (E₂.sc pq).X₁ := by
      change (serreFirstPageRow p R q).X ((ComplexShape.down ℕ).prev 0) =
        E₂.X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq)
      rw [hprevR, hprevE, serreFirstPageRow_X]
      congr 1
    have hX2 : ((serreFirstPageRow p R q).sc 0).X₂ = (E₂.sc pq).X₂ :=
      serreFirstPageRow_X p R q 0
    have hcomm : eqToHom hX1 ≫ (E₂.sc pq).f = ((serreFirstPageRow p R q).sc 0).f ≫ eqToHom hX2 := by
      change eqToHom hX1 ≫ E₂.d ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq) pq =
        (serreFirstPageRow p R q).d ((ComplexShape.down ℕ).prev 0) 0 ≫ eqToHom hX2
      have hp1 : (1 - (q : ℤ) - 2 * ((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ) - 1) = (1 - (q : ℤ) - 2, 0) := by
        ext
        · simp
        · simp
      have hp0 : (1 - (q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) - 1) = pq := by
        ext
        · simp [pq]
        · simp [pq]
      rw [complex_d_congr E₂ hprevE rfl, complex_d_congr (serreFirstPageRow p R q) hprevR rfl,
        serreFirstPageRow_d, complex_d_congr E₂ hp1 hp0]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
      rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans]
    exact shortComplexHomologyIsoCokernel ((serreFirstPageRow p R q).sc 0) hgR ≪≫
      cokernelIsoOfEq (eqToIso hX1) (eqToIso hX2) _ _ hcomm ≪≫
      (shortComplexHomologyIsoCokernel (E₂.sc pq) hgE).symm
  | succ m =>
    have hprevR : (ComplexShape.down ℕ).prev (m + 1) = m + 2 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)
    have hnextR : (ComplexShape.down ℕ).next (m + 1) = m :=
      (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)
    have hprevE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq =
        (1 - (q : ℤ) - 2 * ((m + 2 : ℕ) : ℤ), ((m + 2 : ℕ) : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev_eq' (by
        simp [pq, ComplexShape.up']
        omega)
    have hnextE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq =
        (1 - (q : ℤ) - 2 * (m : ℤ), (m : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next_eq' (by
        simp [pq, ComplexShape.up']
        omega)
    have hX1 : ((serreFirstPageRow p R q).sc (m + 1)).X₁ = (E₂.sc pq).X₁ := by
      change (serreFirstPageRow p R q).X ((ComplexShape.down ℕ).prev (m + 1)) =
        E₂.X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq)
      rw [hprevR, hprevE, serreFirstPageRow_X]
    have hX2 : ((serreFirstPageRow p R q).sc (m + 1)).X₂ = (E₂.sc pq).X₂ :=
      serreFirstPageRow_X p R q (m + 1)
    have hX3 : ((serreFirstPageRow p R q).sc (m + 1)).X₃ = (E₂.sc pq).X₃ := by
      change (serreFirstPageRow p R q).X ((ComplexShape.down ℕ).next (m + 1)) =
        E₂.X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq)
      rw [hnextR, hnextE, serreFirstPageRow_X]
    have hsc : (serreFirstPageRow p R q).sc (m + 1) ≅ E₂.sc pq :=
      ShortComplex.isoMk (eqToIso hX1) (eqToIso hX2) (eqToIso hX3)
        (by
          change eqToHom hX1 ≫ E₂.d ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq) pq =
            (serreFirstPageRow p R q).d ((ComplexShape.down ℕ).prev (m + 1)) (m + 1) ≫ eqToHom hX2
          rw [complex_d_congr (serreFirstPageRow p R q) hprevR rfl, serreFirstPageRow_d,
            complex_d_congr E₂ hprevE rfl]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans])
        (by
          change eqToHom hX2 ≫ E₂.d pq ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).next pq) =
            (serreFirstPageRow p R q).d (m + 1) ((ComplexShape.down ℕ).next (m + 1)) ≫ eqToHom hX3
          rw [complex_d_congr (serreFirstPageRow p R q) rfl hnextR, serreFirstPageRow_d,
            complex_d_congr E₂ rfl hnextE]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          rfl)
    exact ShortComplex.homologyMapIso hsc

end FirstPageRow

section HurewiczFirstDiff

variable {E B : TopCat.{u}} {p : E ⟶ B} [T2Space B] [CWComplex (univ : Set B)]

/-- Identification of the `k`-th term of the `q`-th first-page row with the relative homology of
the `k`-th preimage-skeleton pair `(p⁻¹(X^k), p⁻¹(X^{k-1}))`. -/
def serreFirstPageXIsoPreimagePair (p : E ⟶ B) (R : Type u) [CommRing R] (k q : ℕ) :
    (serreFirstPageRow p R q).X k ≅
      (TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k).singularHomology
        (ModuleCat.of R R) (k + q) :=
  eqToIso (serreFirstPageRow_X p R q k) ≪≫
    TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
      (TauCeti.monotone_preimageSkeleton p)
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
      (-(k + q : ℕ)) (by omega) (k + q) rfl ≪≫
    eqToIso (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + q))
      (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
        (p := p) k ((k : ℤ) - 1) rfl))

/-- Explicit inverse formula for `serreFirstPageXIsoPreimagePair`. -/
theorem serreFirstPageXIsoPreimagePair_inv (p : E ⟶ B) (R : Type u) [CommRing R] (k q : ℕ) :
    (serreFirstPageXIsoPreimagePair p R k q).inv =
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + q))
        (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
          (p := p) k ((k : ℤ) - 1) rfl)).symm ≫
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
        (TauCeti.monotone_preimageSkeleton p)
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
        (-(k + q : ℕ)) (by omega) (k + q) rfl).inv ≫
      eqToHom (serreFirstPageRow_X p R q k).symm := by
  simp [serreFirstPageXIsoPreimagePair]

private theorem ofInclusions_preimageSkeleton_eq_preimageSkeletonTriple (p : E ⟶ B) (k : ℕ) :
    TauCeti.TopTriple.ofInclusions
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p (by omega : (k : ℤ) - 1 ≤ k))
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
          (by omega : (k : ℤ) ≤ (k : ℤ) + 1)) =
      preimageSkeletonTriple p k := by
  have h0 : TauCeti.preimageSkeleton (univ : Set B) p ((k : ℤ) - 1) =
      p ⁻¹' (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) := by
    rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) - 1 + 1).toNat = k by omega]
  have h1 : TauCeti.preimageSkeleton (univ : Set B) p (k : ℤ) =
      p ⁻¹' (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := by
    rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) + 1).toNat = k + 1 by omega]
  have h2 : TauCeti.preimageSkeleton (univ : Set B) p ((k : ℤ) + 1) =
      p ⁻¹' (skeletonLT (univ : Set B) ((k + 2 : ℕ) : ℕ∞) : Set B) := by
    rw [TauCeti.preimageSkeleton_def, show ((k : ℤ) + 1 + 1).toNat = k + 2 by omega]
  generalize TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
    (by omega : (k : ℤ) - 1 ≤ k) = hab
  generalize TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
    (by omega : (k : ℤ) ≤ (k : ℤ) + 1) = hbc
  revert hab hbc
  rw [h0, h1, h2]
  intro hab hbc
  rfl

private theorem filteredSpaceSpectralSequenceFirstPageXIso_congr {Y : TopCat.{u}}
    {X : ℤ → Set Y} (hX : Monotone X) (R : Type u) [CommRing R]
    {pq₁ pq₂ : ℤ × ℤ} (hpq : pq₁ = pq₂) (a₁ a₂ b₁ b₂ m₁ m₂ : ℤ) (n₁ n₂ : ℕ)
    (ha₁ : a₁ = pq₁.2) (hb₁ : b₁ = pq₁.2 + 1) (hm₁ : m₁ = pq₁.1 + pq₁.2) (hn₁ : m₁ = -n₁)
    (ha₂ : a₂ = pq₂.2) (hb₂ : b₂ = pq₂.2 + 1) (hm₂ : m₂ = pq₂.1 + pq₂.2) (hn₂ : m₂ = -n₂) :
    eqToHom (congrArg (((TauCeti.filteredSpaceSpectralSequence (ModuleCat.of R R) hX).page 2).X)
        hpq.symm) ≫
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX
        pq₁ a₁ b₁ ha₁ hb₁ m₁ hm₁ n₁ hn₁).hom =
    (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX
      pq₂ a₂ b₂ ha₂ hb₂ m₂ hm₂ n₂ hn₂).hom ≫
      eqToHom (by
        subst hpq ha₁ hb₁ hm₁ ha₂ hb₂ hm₂
        have hn : n₁ = n₂ := by omega
        subst hn
        rfl) := by
  subst hpq ha₁ hb₁ hm₁ ha₂ hb₂ hm₂
  have hn : n₁ = n₂ := by omega
  subst hn
  simp

private theorem singularHomologyδ_eqToHom_congr (R : Type u) [CommRing R]
    {T₁ T₂ : TauCeti.TopTriple.{u}} (hT : T₁ = T₂) {n₁ n₂ m : ℕ} (hn : n₁ = n₂)
    (h1 : m + 1 = n₁) (h2 : m + 1 = n₂) :
    eqToHom (by
        subst hT hn
        rfl) ≫
        T₂.singularHomologyδ (ModuleCat.of R R) n₂ m h2 =
      T₁.singularHomologyδ (ModuleCat.of R R) n₁ m h1 ≫
        eqToHom (by
          subst hT
          rfl) := by
  subst hT hn
  simp

private theorem ofInclusion_congr {X : TopCat.{u}} {A B A' B' : Set X} (hA : A = A') (hB : B = B')
    (hab : A ⊆ B) (hab' : A' ⊆ B') :
    TopPair.ofInclusion hab = TopPair.ofInclusion hab' := by
  subst hA hB
  rfl

private theorem serreFirstPageRow_d_eq_preimageTriple (p : E ⟶ B) (R : Type u) [CommRing R]
    (k q : ℕ) :
    (serreFirstPageRow p R q).d (k + 1) k =
      (serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫
        (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        (serreFirstPageXIsoPreimagePair p R k q).inv := by
  let p₀ : ℤ := 1 - (q : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)
  have h1 := TauCeti.filteredSpaceSpectralSequence_first_page_d_eq (ModuleCat.of R R)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) (q := (k : ℤ)) p₀ (k + q)
    (by
      simp [p₀]
      omega)
  have hpq1 : (1 - (q : ℤ) - 2 * ((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ) - 1) = (p₀, (k : ℤ)) := by
    ext
    · simp [p₀]
    · simp
  have hpq0 : (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) = (p₀ + 2, (k : ℤ) - 1) :=
    Prod.ext (by
      simp [p₀]
      omega) rfl
  have hd : (serreFirstPageRow p R q).d (k + 1) k =
      eqToHom (serreFirstPageRow_X p R q (k + 1)) ≫
      eqToHom (congrArg
        (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).X) hpq1) ≫
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).d
        (p₀, (k : ℤ)) (p₀ + 2, (k : ℤ) - 1) ≫
      eqToHom (congrArg
        (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).X) hpq0.symm) ≫
      eqToHom (serreFirstPageRow_X p R q k).symm := by
    rw [serreFirstPageRow_d, complex_d_congr
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2) hpq1 hpq0]
    simp only [Category.assoc]
  rw [hd, h1]
  have hL := filteredSpaceSpectralSequenceFirstPageXIso_congr
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) R hpq1.symm
    (k : ℤ) (((k + 1 : ℕ) : ℤ) - 1) ((k : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - 1 + 1)
    (p₀ + (k : ℤ)) (-(k + 1 + q : ℕ)) (k + q + 1) (k + 1 + q)
    rfl rfl rfl (by
      simp [p₀]
      omega) rfl rfl (by omega) rfl
  have hR := filteredSpaceSpectralSequenceFirstPageXIso_congr
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) R hpq0
    ((k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) (k : ℤ)
    (-(k + q : ℕ)) (p₀ + (k : ℤ) + 1) (k + q) (k + q)
    rfl rfl (by omega) rfl rfl (by omega) (by
      simp [p₀]
      omega) (by
      simp [p₀]
      omega)
  have hPairR :
      TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (k : ℤ) - 1 ≤ k)) =
      TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (k : ℤ) - 1 ≤ (k : ℤ) - 1 + 1)) :=
    ofInclusion_congr rfl (congrArg (TauCeti.preimageSkeleton (univ : Set B) p) (by omega)) _ _
  have hPairL :
      TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (k : ℤ) ≤ (k : ℤ) + 1)) =
      TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : ((k + 1 : ℕ) : ℤ) - 1 ≤ ((k + 1 : ℕ) : ℤ) - 1 + 1)) :=
    ofInclusion_congr (congrArg (TauCeti.preimageSkeleton (univ : Set B) p) (by omega))
      (congrArg (TauCeti.preimageSkeleton (univ : Set B) p) (by omega)) _ _
  have hHomR :
      (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (k : ℤ) - 1 ≤ k))).singularHomology (ModuleCat.of R R) (k + q) =
      (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (k : ℤ) - 1 ≤ (k : ℤ) - 1 + 1))).singularHomology (ModuleCat.of R R) (k + q) :=
    congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + q)) hPairR
  have hHomL :
      (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : ((k + 1 : ℕ) : ℤ) - 1 ≤ ((k + 1 : ℕ) : ℤ) - 1 + 1))).singularHomology
          (ModuleCat.of R R) (k + 1 + q) =
      (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (k : ℤ) ≤ (k : ℤ) + 1))).singularHomology (ModuleCat.of R R) (k + q + 1) :=
    congrArg₂ (fun (P : TopPair.{u}) (n : ℕ) ↦ P.singularHomology (ModuleCat.of R R) n)
      hPairL.symm (by omega)
  have hRinv :
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (TauCeti.monotone_preimageSkeleton p) (p₀ + 2, (k : ℤ) - 1) ((k : ℤ) - 1) (k : ℤ)
          rfl (by omega) (p₀ + (k : ℤ) + 1) (by omega) (k + q) (by
            simp [p₀]
            omega)).inv ≫
        eqToHom (congrArg
          (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2).X) hpq0.symm) =
      eqToHom hHomR ≫
        (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (TauCeti.monotone_preimageSkeleton p) (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
          ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl (-(k + q : ℕ)) (by omega) (k + q) rfl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hR
  have hT := singularHomologyδ_eqToHom_congr R
    (ofInclusions_preimageSkeleton_eq_preimageSkeletonTriple p k)
    (show k + q + 1 = k + 1 + q by omega) rfl (by omega)
  simp only [serreFirstPageXIsoPreimagePair, Iso.trans_hom, Iso.trans_inv, eqToIso.hom,
    eqToIso.inv, Category.assoc]
  refine congrArg (eqToHom (serreFirstPageRow_X p R q (k + 1)) ≫ ·) ?_
  refine ((Category.assoc _ _ _).symm.trans (hL =≫ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (hRinv =≫ _))))).trans ?_
  have hmid :
      eqToHom hHomL ≫
        (TauCeti.TopTriple.ofInclusions
          (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p (by omega : (k : ℤ) - 1 ≤ k))
          (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
            (by omega : (k : ℤ) ≤ (k : ℤ) + 1))).singularHomologyδ (ModuleCat.of R R)
          (k + q + 1) (k + q) rfl ≫
        eqToHom hHomR =
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + 1 + q))
        (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
          (p := p) (k + 1) (((k + 1 : ℕ) : ℤ) - 1) rfl)) ≫
        (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + q))
          (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
            (p := p) k ((k : ℤ) - 1) rfl)).symm := by
    let eR := eqToHom (congrArg
      (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + q))
      (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
        (p := p) k ((k : ℤ) - 1) rfl)).symm
    have hT' := congrArg (fun φ ↦ eqToHom hHomL ≫ φ ≫ eR) hT.symm
    have hT_L :
        eqToHom hHomL ≫
          ((TauCeti.TopTriple.ofInclusions
            (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p (by omega : (k : ℤ) - 1 ≤ k))
            (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
              (by omega : (k : ℤ) ≤ (k : ℤ) + 1))).singularHomologyδ (ModuleCat.of R R)
            (k + q + 1) (k + q) rfl ≫
          eqToHom (by
            rw [ofInclusions_preimageSkeleton_eq_preimageSkeletonTriple p k]
            rfl)) ≫ eR =
        eqToHom hHomL ≫
          (TauCeti.TopTriple.ofInclusions
            (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p (by omega : (k : ℤ) - 1 ≤ k))
            (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
              (by omega : (k : ℤ) ≤ (k : ℤ) + 1))).singularHomologyδ (ModuleCat.of R R)
            (k + q + 1) (k + q) rfl ≫
          eqToHom hHomR :=
      congrArg (eqToHom hHomL ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))
    have hT_R :
        eqToHom hHomL ≫
          (eqToHom ((congrArg (fun T : TauCeti.TopTriple.{u} ↦
              (TauCeti.TopTriple.outerPair.obj T).singularHomology (ModuleCat.of R R) (k + q + 1))
              (ofInclusions_preimageSkeleton_eq_preimageSkeletonTriple p k)).trans
            (by rw [show k + q + 1 = k + 1 + q by omega])) ≫
            (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
              (by omega)) ≫ eR =
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) (k + 1 + q))
          (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
            (p := p) (k + 1) (((k + 1 : ℕ) : ℤ) - 1) rfl)) ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫ eR :=
      (congrArg (eqToHom hHomL ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (eqToHom_trans _ _ =≫ _))
    exact hT_L.symm.trans (hT'.trans hT_R)
  have hmid' := congrArg (· ≫
    (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
      (TauCeti.monotone_preimageSkeleton p) (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
      ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl (-(k + q : ℕ)) (by omega) (k + q) rfl).inv ≫
    eqToHom (serreFirstPageRow_X p R q k).symm) hmid
  exact (Category.assoc _ _ _).symm.trans
    (((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm =≫ _)).trans
      (hmid'.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

variable [SimplyConnectedSpace B] (Λ : TauCeti.LiftingFunction p.hom) (R : Type u) [CommRing R]

private theorem preimageSkeletonIsoCoprod_inv_comp_cellCoprodProj (b₀ : B) (k q : ℕ)
    (i : cell (univ : Set B) k) :
    let M := ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (p.fiber b₀)
    (preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫ cellCoprodProj (univ : Set B) R M k i =
      probe Λ R k q i ≫ (thetaBall R k q (p.fiber (map k i 0))).inv ≫
        (scFiberTransIso Λ R b₀ (map k i 0) q).inv := by
  classical
  intro M
  rw [Iso.inv_comp_eq]
  refine Sigma.hom_ext _ _ fun l ↦ ?_
  rw [iota_cellCoprodProj, iota_preimageSkeletonIsoCoprod_hom_assoc]
  by_cases hli : l = i
  · subst hli
    rw [ite_eq_left rfl, ← Category.assoc (cellSummand Λ R k q l),
      cellSummand_comp_probe_self Λ R k q l, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  · rw [ite_eq_right hli, ← Category.assoc (cellSummand Λ R k q l),
      cellSummand_comp_probe_of_ne Λ R k q hli, zero_comp, comp_zero]

/-- **First-page row equals cellular chains with fibre homology coefficients (Hurewicz case).**
For a Hurewicz fibration `p : E ⟶ B` with lifting function `Λ` over a simply connected CW complex
`B`, basepoint `b₀ : B`, and commutative ring `R`, the `q`-th row `k ↦ E¹_{k, q}` of the Serre
spectral sequence is isomorphic as a chain complex to the cellular chain complex
`C_*(B; H_q(p⁻¹(b₀); R))`. -/
def serreFirstPageRowIsoCellularChainComplexOfLifting (b₀ : B) (q : ℕ) :
    serreFirstPageRow p R q ≅
      TauCeti.cellularChainComplex (univ : Set B)
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀)) := by
  let M := ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀)
  refine ?_ ≪≫ cellularChainComplexTensorIso (univ : Set B) R M
  let compIso (k : ℕ) :
      (serreFirstPageRow p R q).X k ≅
        (((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of R R))).X k :=
    serreFirstPageXIsoPreimagePair p R k q ≪≫
      (preimageSkeletonIsoCoprod Λ R b₀ k q).symm ≪≫
      (Limits.Sigma.mapIso fun _ ↦ (λ_ M).symm) ≪≫
      asIso (sigmaComparison (tensorRight M)
        (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R)) ≪≫
      whiskerRightIso (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).symm M ≪≫
      eqToIso (by simp [TauCeti.cellularChainComplex_X])
  refine HomologicalComplex.Hom.isoOfComponents compIso ?_
  intro a k hab
  have hab' : k + 1 = a := by simpa using hab
  subst hab'
  rw [serreFirstPageRow_d_eq_preimageTriple p R k q]
  simp only [compIso, Functor.mapHomologicalComplex_obj_d, TauCeti.cellularChainComplex_d,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, whiskerRightIso_hom, eqToIso.hom, Functor.map_comp,
    eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [show ((tensorRight M).map (TauCeti.cellularDifferential (univ : Set B)
      (ModuleCat.of R R) k)) =
      TauCeti.cellularDifferential (univ : Set B) (ModuleCat.of R R) k ▷ M from rfl]
  have hmid :
      (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        (preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫
        (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
        sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
        ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M) =
      (preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).inv ≫
        (Limits.Sigma.map fun _ : cell (univ : Set B) (k + 1) ↦ (λ_ M).inv) ≫
        sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) (k + 1) ↦ ModuleCat.of R R) ≫
        ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) (k + 1)).inv ▷ M) ≫
        (TauCeti.cellularDifferential (univ : Set B) (ModuleCat.of R R) k ▷ M) := by
    let eC := whiskerRightIso (TauCeti.cellularChainGroupIso (univ : Set B)
      (ModuleCat.of R R) k).symm M
    let eS := asIso (sigmaComparison (tensorRight M)
      (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R))
    let eL := Limits.Sigma.mapIso fun _ : cell (univ : Set B) k ↦ (λ_ M).symm
    let eFull :
        (∐ fun _ : cell (univ : Set B) k ↦ M) ≅
          TauCeti.cellularChainGroup (univ : Set B) (ModuleCat.of R R) k ⊗ M :=
      eL ≪≫ eS ≪≫ eC
    have heFull_hom : eFull.hom =
        (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
          sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
          ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M) := by
      have hhomMap : eL.hom = Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv := by
        refine Sigma.hom_ext _ _ fun l ↦ ?_
        simp [eL]
      simp [eFull, hhomMap, eS, eC]
    have heFull_inv : eFull.inv =
        ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).hom ▷ M) ≫
          inv (sigmaComparison (tensorRight M)
            (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R)) ≫
          (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).hom) := by
      have hinvMap : eL.inv = Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).hom := by
        refine Sigma.hom_ext _ _ fun l ↦ ?_
        simp [eL]
      simp [eFull, eC, eS, hinvMap]
    refine (cancel_mono eFull.inv).1 ?_
    refine (cancel_epi (preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).hom).1 ?_
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    refine coprod_hom_ext_of_cellCoprodProj (univ : Set B) R M k fun i ↦ ?_
    have hL :
        Sigma.ι (fun _ : cell (univ : Set B) (k + 1) ↦ M) j ≫
          ((preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).hom ≫
            ((preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
                (by omega) ≫
              (preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫
              (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
              sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
              ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M)) ≫
            eFull.inv) ≫
          cellCoprodProj (univ : Set B) R M k i =
        TauCeti.cellularIncidence (univ : Set B) R k i j • 𝟙 M := by
      have hcancel :
          ((Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
            sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
            ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M)) ≫
          eFull.inv = 𝟙 _ := by
        rw [← heFull_hom, Iso.hom_inv_id]
      have h1 :
          ((preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
              (by omega) ≫
            (preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫
            (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
            sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
            ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M)) ≫
          eFull.inv =
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          (preimageSkeletonIsoCoprod Λ R b₀ k q).inv := by
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcancel |>.trans (Category.comp_id _))
      have h2 :
          Sigma.ι (fun _ : cell (univ : Set B) (k + 1) ↦ M) j ≫
            ((preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).hom ≫
              ((preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
                  (by omega) ≫
                (preimageSkeletonIsoCoprod Λ R b₀ k q).inv)) ≫
            cellCoprodProj (univ : Set B) R M k i =
          (Sigma.ι (fun _ : cell (univ : Set B) (k + 1) ↦ M) j ≫
            (preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).hom) ≫
            (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
              (by omega) ≫
            ((preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫ cellCoprodProj (univ : Set B) R M k i) :=
        (Category.assoc _ _ _).symm.trans
          (((Category.assoc _ _ _).symm =≫ _).trans
            ((Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
      refine (congrArg (fun φ ↦ Sigma.ι _ j ≫
        ((preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).hom ≫ φ) ≫
        cellCoprodProj (univ : Set B) R M k i) h1).trans (h2.trans ?_)
      rw [iota_preimageSkeletonIsoCoprod_hom]
      refine (congrArg (((scFiberTransIso Λ R b₀ (map (k + 1) j 0) q).hom ≫
          cellSummand Λ R (k + 1) q j) ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫ ·)
        (preimageSkeletonIsoCoprod_inv_comp_cellCoprodProj Λ R b₀ k q i)).trans ?_
      have h3 :
          ((scFiberTransIso Λ R b₀ (map (k + 1) j 0) q).hom ≫ cellSummand Λ R (k + 1) q j) ≫
            (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
              (by omega) ≫
            probe Λ R k q i ≫ (thetaBall R k q (p.fiber (map k i 0))).inv ≫
            (scFiberTransIso Λ R b₀ (map k i 0) q).inv =
          (scFiberTransIso Λ R b₀ (map (k + 1) j 0) q).hom ≫
            (cellSummand Λ R (k + 1) q j ≫
              (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
                (by omega) ≫
              probe Λ R k q i) ≫
            (thetaBall R k q (p.fiber (map k i 0))).inv ≫
            (scFiberTransIso Λ R b₀ (map k i 0) q).inv := by
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
      refine h3.trans ((congrArg (fun φ ↦
        (scFiberTransIso Λ R b₀ (map (k + 1) j 0) q).hom ≫ φ ≫
          (thetaBall R k q (p.fiber (map k i 0))).inv ≫
          (scFiberTransIso Λ R b₀ (map k i 0) q).inv)
        (cellSummand_comp_tripleDelta_comp_probe Λ R k q j i)).trans ?_)
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, scFiberTransIso_trans, Iso.hom_inv_id]
    have hR :
        Sigma.ι (fun _ : cell (univ : Set B) (k + 1) ↦ M) j ≫
          ((preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).hom ≫
            ((preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).inv ≫
              (Limits.Sigma.map fun _ : cell (univ : Set B) (k + 1) ↦ (λ_ M).inv) ≫
              sigmaComparison (tensorRight M)
                (fun _ : cell (univ : Set B) (k + 1) ↦ ModuleCat.of R R) ≫
              ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) (k + 1)).inv ▷ M) ≫
              (TauCeti.cellularDifferential (univ : Set B) (ModuleCat.of R R) k ▷ M)) ≫
            eFull.inv) ≫
          cellCoprodProj (univ : Set B) R M k i =
        TauCeti.cellularIncidence (univ : Set B) R k i j • 𝟙 M := by
      rw [heFull_inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_map_assoc]
      have hsc :
          Sigma.ι (fun _ : cell (univ : Set B) (k + 1) ↦ (𝟙_ (ModuleCat.{u} R) ⊗ M)) j ≫
            sigmaComparison (tensorRight M)
              (fun _ : cell (univ : Set B) (k + 1) ↦ ModuleCat.of R R) =
          Sigma.ι (fun _ : cell (univ : Set B) (k + 1) ↦ ModuleCat.of R R) j ▷ M :=
        ι_comp_sigmaComparison (tensorRight M)
          (fun _ : cell (univ : Set B) (k + 1) ↦ ModuleCat.of R R) j
      rw [reassoc_of% hsc, ← comp_whiskerRight_assoc]
      have hentry := cellularDifferential_tensorRight_entry (univ : Set B) R M k j i
      simp only [Category.assoc] at hentry
      rw [hentry, Linear.comp_smul, Iso.inv_hom_id]
    exact hL.trans hR.symm
  let eX := eqToHom (congrArg (tensorRight M).obj
    (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) k).symm)
  have hmid' := congrArg (fun φ ↦ (serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫ φ ≫ eX) hmid
  have hcancelR :
      ((preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
          (by omega) ≫
        (serreFirstPageXIsoPreimagePair p R k q).inv) ≫
        (serreFirstPageXIsoPreimagePair p R k q).hom =
      (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
        (by omega) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id _) |>.trans (Category.comp_id _))
  have hRgoal := congrArg (fun φ ↦ (serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫ φ ≫
    (preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫
    (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
    sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
    ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M) ≫ eX) hcancelR
  have hmapL : ∀ m : ℕ, (Limits.Sigma.mapIso fun _ : cell (univ : Set B) m ↦ (λ_ M).symm).hom =
      Limits.Sigma.map fun _ : cell (univ : Set B) m ↦ (λ_ M).inv := fun m ↦ by
    refine Sigma.hom_ext _ _ fun l ↦ ?_
    simp
  rw [hmapL (k + 1), hmapL k]
  have hAssoc5 : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : ModuleCat.{u} R}
      (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃) (f₄ : X₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅) (f₆ : X₅ ⟶ X₆),
      (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ f₆ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ := fun _ _ _ _ _ _ ↦ by
    simp only [Category.assoc]
  have hstepA :
      (serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫
          (preimageSkeletonIsoCoprod Λ R b₀ (k + 1) q).inv ≫
          (Limits.Sigma.map fun _ : cell (univ : Set B) (k + 1) ↦ (λ_ M).inv) ≫
          sigmaComparison (tensorRight M)
            (fun _ : cell (univ : Set B) (k + 1) ↦ ModuleCat.of R R) ≫
          ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) (k + 1)).inv ▷ M) ≫
          (TauCeti.cellularDifferential (univ : Set B) (ModuleCat.of R R) k ▷ M) ≫ eX =
        (serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫
          (preimageSkeletonTriple p k).singularHomologyδ (ModuleCat.of R R) (k + 1 + q) (k + q)
            (by omega) ≫
          (preimageSkeletonIsoCoprod Λ R b₀ k q).inv ≫
          (Limits.Sigma.map fun _ : cell (univ : Set B) k ↦ (λ_ M).inv) ≫
          sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of R R) ≫
          ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) k).inv ▷ M) ≫ eX :=
    (congrArg ((serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫ ·)
      (hAssoc5 _ _ _ _ _ _).symm).trans
      (hmid'.symm.trans (congrArg ((serreFirstPageXIsoPreimagePair p R (k + 1) q).hom ≫ ·)
        (hAssoc5 _ _ _ _ _ _)))
  exact hstepA.trans hRgoal.symm

/-- On degree `0`, the cellular-chains identification of the `q`-th first-page row sends the
`0`-cell summand `j₀` to the corresponding `0`-cell basis tensor in `C_0(B; R) ⊗ H_q(F; R)`. -/
theorem serreFirstPageRowIsoCellularChainComplexOfLifting_hom_f_zero
    (b₀ : B) (q : ℕ) (j₀ : cell (univ : Set B) 0) :
    let M := ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀)
    Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
      (preimageSkeletonIsoCoprod Λ R b₀ 0 q).hom ≫
      (serreFirstPageXIsoPreimagePair p R 0 q).inv ≫
      (serreFirstPageRowIsoCellularChainComplexOfLifting Λ R b₀ q ≪≫
        (cellularChainComplexTensorIso (univ : Set B) R M).symm).hom.f 0 =
    (λ_ M).inv ≫
      (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M) ≫
      ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) 0).inv ▷ M) ≫
      eqToHom (congrArg (tensorRight M).obj
        (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) 0).symm) := by
  intro M
  dsimp only [serreFirstPageRowIsoCellularChainComplexOfLifting]
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  simp only [HomologicalComplex.Hom.isoOfComponents_hom_f, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, whiskerRightIso_hom, eqToIso.hom, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  have hsc :
      Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ (𝟙_ (ModuleCat.{u} R) ⊗ M)) j₀ ≫
        sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) =
      Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M :=
    ι_comp_sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀
  rw [Sigma.ι_mapIso_hom_assoc, Iso.symm_hom]
  change (λ_ M).inv ≫
    Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ (𝟙_ (ModuleCat.{u} R) ⊗ M)) j₀ ≫ _ = _
  rw [reassoc_of% hsc]

end HurewiczFirstDiff

section SecondPageIdentification

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-- Simply-connected fibre homology transport isomorphism for any Serre fibration over a
path-connected base. -/
def serreFiberTransportIso (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R]
    [PathConnectedSpace B] (b₁ b₂ : B) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₁) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₂) :=
  let γ : Path b₁ b₂ := (PathConnectedSpace.joined b₁ b₂).somePath
  { hom := TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of R R) q γ
    inv := TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of R R) q γ.symm
    hom_inv_id := by
      rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
        TauCeti.TopCat.fiberHomologyTransport_congr hp _ q (Path.Homotopic.trans_symm γ),
        TauCeti.TopCat.fiberHomologyTransport_refl]
    inv_hom_id := by
      rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
        TauCeti.TopCat.fiberHomologyTransport_congr hp _ q (Path.Homotopic.symm_trans γ),
        TauCeti.TopCat.fiberHomologyTransport_refl] }

/-- Fibre homology transport along any path commutes with the fibre inclusions into the total
space `E`. -/
theorem serreFiberTransportIso_hom_comp_fiberIota (hp : TauCeti.TopCat.serreFibrations p)
    (R : Type u) [CommRing R] [PathConnectedSpace B] (b₁ b₂ : B) (n : ℕ) :
    (serreFiberTransportIso hp R b₁ b₂ n).hom ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map (p.fiberι b₂) =
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map (p.fiberι b₁) := by
  let γ := (PathConnectedSpace.joined b₁ b₂).somePath
  let g := (TopCat.pathEquiv.symm γ).hom
  have h0 : g 0 = b₁ := (TopCat.pathEquiv.symm γ).hom₀
  have h1 : g 1 = b₂ := (TopCat.pathEquiv.symm γ).hom₁
  have htr := TauCeti.TopCat.pullbackFiberTransport_comp_map_pullbackFiberι hp
    (ModuleCat.of R R) n g h0 h1
  have hpost := congrArg (· ≫ ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R R)).map (TopCat.pullbackSnd g p)) htr
  simp only [Category.assoc, ← Functor.map_comp,
    TopCat.Hom.pullbackFiberι_comp_pullbackSnd] at hpost
  change TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of R R) n γ ≫ _ = _
  rw [TauCeti.TopCat.fiberHomologyTransport_eq_pullbackFiberTransport]
  exact hpost

/-- **The `E²`-page of the Serre spectral sequence over a simply connected CW complex.**
For any Serre fibration `p : E ⟶ B` over a simply connected CW complex `B`, basepoint `b₀ : B`,
and commutative ring `R`,
`E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))`. -/
def serreSecondPageIsoSingularHomology [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R]
    (b₀ : B) (k q : ℕ) :
    ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3).X
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B :=
  let h3 : (2 : ℤ) ≤ 3 := by omega
  have : IsIso (((serreSpectralSequenceMappingPathMap (univ : Set B) p R).hom 3 h3).f
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)) :=
    isIso_serreSpectralSequenceMappingPathMap_hom_f (univ : Set B) hp R 3 h3 _
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      ((mappingPathIncl_commSq p).fiberMap b₀)) :=
    (isWeakHomotopyEquivalence_mappingPathIncl_fiberMap hp b₀).isIso_singularHomologyMap
      (ModuleCat.of R R) q
  let Λ := TauCeti.MappingPathSpace.endpointLiftingFunction p.hom
  let eMP :
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3).X
          (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ≅
        ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) (mappingPathProj p) R).page 3).X
          (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) :=
    asIso (((serreSpectralSequenceMappingPathMap (univ : Set B) p R).hom 3 h3).f _)
  let eFib :
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          ((mappingPathProj p).fiber b₀) ≅
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀) :=
    (asIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      ((mappingPathIncl_commSq p).fiberMap b₀))).symm
  eMP ≪≫
    (serreFirstPageRowHomologyIsoSecondPage (mappingPathProj p) R q k).symm ≪≫
    HomologicalComplex.homologyMapIso
      (serreFirstPageRowIsoCellularChainComplexOfLifting (p := mappingPathProj p)
        Λ R b₀ q) k ≪≫
    TauCeti.cellularSingularHomologyIsoUniv _ k ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} R) k).mapIso eFib).app B

/-- The CW approximation of a simply connected space is simply connected. -/
scoped instance simplyConnectedSpace_sigmaCWApproximation (X : TopCat.{u})
    [SimplyConnectedSpace X] :
    SimplyConnectedSpace (TauCeti.sigmaCWApproximation X) :=
  (((TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap X).isNConnected
    2).simplyConnectedSpace_iff le_rfl).2 inferInstance

/-- **The `E²`-page of the Serre spectral sequence over an arbitrary simply connected base.**
For any Serre fibration `p : E ⟶ B` over an arbitrary simply connected space `B`, basepoint
`b₀ : B`, and commutative ring `R`,
`E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))`. -/
def arbitraryBaseSerreSecondPageIsoSingularHomology [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R] (b₀ : B) (k q : ℕ) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B :=
  let g := TauCeti.sigmaCWApproximationMap B
  let hg : g.hom.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  let b₁ : TauCeti.sigmaCWApproximation B := Classical.choice inferInstance
  let p' := TopCat.pullbackFst g p
  let hp' := TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g
  let eFib :
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p'.fiber b₁) ≅
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b₀) :=
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).mapIso
      (p.fiberPullbackFstIso g b₁) ≪≫ serreFiberTransportIso hp R (g b₁) b₀ q
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b₀))).map g) :=
    hg.isIso_singularHomologyMap _ k
  serreSecondPageIsoSingularHomology hp' R b₁ k q ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} R) k).mapIso eFib).app
      (TauCeti.sigmaCWApproximation B) ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b₀))).map g)

end SecondPageIdentification

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
