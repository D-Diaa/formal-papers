module

public import PaperLib.KnotTheory.FloerHomology.GridHomologyStructure
public import PaperLib.KnotTheory.FloerHomology.GridRealization.Bigraded
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Basic
public import TauCeti.KnotTheory.Grid.Homology.FullyBlockedBigraded
public import TauCeti.KnotTheory.Grid.XHomotopy.Basic

import PaperLib.KnotTheory.Grid.GridNumber
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Module.GradedModule.Shift
import TauCeti.KnotTheory.Grid.Differential.Symmetry
import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked
import TauCeti.KnotTheory.Grid.Homology.Symmetry
import TauCeti.KnotTheory.Grid.XHomotopy.SimplyBlocked
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Universal-Coefficient Torsion Invariance, Bigraded Stabilization, and Marking-Swap Symmetry

This module under standard Lean axioms establishes three structural properties of knot grid
homology over fields
of characteristic two:

1. **Universal-coefficient invariance of characteristic-two grid torsion order**:
   for every knot grid diagram `G` (and knot grid link `L`) and every field `K` of characteristic
   two, `hG.torsionOrder K = hG.torsionOrder (ZMod 2)`, proved via a `ZMod 2`-basis coordinate
   decomposition of `GC⁻(G; K)`.
2. **Bigraded stabilization `GH~ ≅ G-hat ⊗ W^{n-1}` (Ozsváth--Stipsicz--Szabó Prop. 4.6.13)**:
   every `X`-marking homotopy `H_k` has `(O-Maslov, Alexander)` bidegree `(-1, -1)`, so the
   partially blocked splitting respects the internal `(ℤ × ℤ)`-bigrading and yields
   `GH~(G) = G-hat(G, i; ZMod 2) * W^{n-1}` in bigraded Poincaré series.
3. **Marking-swap bidegree involution and Alexander symmetry**:
   swapping `O`- and `X`-markings induces the exact bidegree involution
   `(m, a) ↦ (m - 2a - (n - 1), -a - (n - 1))` on `GH~`, yielding lower Alexander vanishing and
   maximal-Alexander negation at total rank `1` for `G-hat`.
-/

public section

open MvPolynomial Polynomial

namespace TauCeti

open PaperLib.KnotTheory.FloerHomology

/-! ### Universal-coefficient invariance of characteristic-2 grid torsion order -/

section UniversalCoeffTorsion

private noncomputable def mapMvPolyAdd' {n : ℕ} {K : Type*} [Field K]
    (ρ : K →+ ZMod 2) : MvPolynomial (Fin n) K →+ MvPolynomial (Fin n) (ZMod 2) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom ρ).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private lemma mapMvPolyAdd'_mul_map_castHom {n : ℕ} {K : Type*} [Field K] [CharP K 2]
    (ρ : K →+ ZMod 2) (hρ : ∀ (a : ZMod 2) (b : K), ρ (ZMod.castHom dvd_rfl K a * b) = a * ρ b)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) (ZMod 2)) :
    mapMvPolyAdd' ρ (p * MvPolynomial.map (ZMod.castHom dvd_rfl K) q) = mapMvPolyAdd' ρ p * q := by
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    ext e; change ρ ((p * MvPolynomial.map (ZMod.castHom dvd_rfl K) (monomial d a)).coeff e) = _
    rw [MvPolynomial.map_monomial, mul_comm p, MvPolynomial.coeff_monomial_mul',
      mul_comm (mapMvPolyAdd' ρ p), MvPolynomial.coeff_monomial_mul']
    split_ifs
    · exact hρ a (p.coeff (e - d))
    · exact map_zero ρ
  | add q₁ q₂ hq₁ hq₂ => rw [map_add, mul_add, map_add, hq₁, hq₂, mul_add]

private lemma map_castHom_unblockedCoefficient' {n : ℕ} (G : GridDiagram n) (K : Type*)
    [Field K] [CharP K 2] (x y : GridState n) :
    MvPolynomial.map (ZMod.castHom dvd_rfl K) (G.unblockedCoefficient (ZMod 2) x y) =
      G.unblockedCoefficient K x y := by
  rw [GridDiagram.unblockedCoefficient_def, GridDiagram.unblockedCoefficient_def, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [GridDiagram.OMonomial_eq_prod_OColumns, GridDiagram.OMonomial_eq_prod_OColumns, map_prod]
    exact Finset.prod_congr rfl fun c _ ↦ MvPolynomial.map_X _ c

private lemma X_pow_smul_unblockedHomologyClass_eq_zero_iff' {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (R : Type*) [Field R] [CharP R 2] (i0 : Fin n) (r : ℕ)
    (w : LinearMap.ker (G.unblockedDifferential R)) :
    let _ := hG.unblockedHomologyModule R
    (Polynomial.X ^ r : Polynomial R) • G.unblockedHomologyClass R w = 0 ↔
      ∃ u, G.unblockedDifferential R u =
        (MvPolynomial.X i0 : MvPolynomial (Fin n) R) ^ r • w.1 := by
  dsimp only; let _ := hG.unblockedHomologyModule R
  rw [← show MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial R))
      ((MvPolynomial.X i0 : MvPolynomial (Fin n) R) ^ r) = Polynomial.X ^ r by simp,
    hG.aeval_smul_unblockedHomology, ← map_smul, GridDiagram.unblockedHomologyClass_eq_zero_iff]
  rfl

/-- **Universal-coefficient invariance of characteristic-two grid torsion order**: for every knot
grid diagram `G` and every field `K` of characteristic two, `hG.torsionOrder K` equals
`hG.torsionOrder (ZMod 2)`. -/
theorem GridDiagram.IsKnot.torsionOrder_eq_torsionOrder_zmod_two {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hG.torsionOrder K = hG.torsionOrder (ZMod 2) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm ?_ (hG.torsionOrder_zmod_two_le K)
  let _ : Algebra (ZMod 2) K := (ZMod.castHom dvd_rfl K).toAlgebra
  let b := Module.Basis.ofVectorSpace (ZMod 2) K
  let ιPoly : MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (ZMod.castHom dvd_rfl K)
  let fC : GridChainMinus (ZMod 2) n → GridChainMinus K n := Finsupp.mapRange ιPoly (map_zero _)
  let gC : _ → GridChainMinus K n → GridChainMinus (ZMod 2) n := fun idx ↦
    Finsupp.mapRange (mapMvPolyAdd' (n := n) (b.coord idx).toAddMonoidHom) (map_zero _)
  have hf_smul : ∀ p c, fC (p • c) = ιPoly p • fC c := fun p c ↦
    Finsupp.ext fun x ↦ by simp [fC, Finsupp.smul_apply]
  have hg_smul : ∀ idx (p : MvPolynomial (Fin n) (ZMod 2)) (c : GridChainMinus K n),
      gC idx (ιPoly p • c) = p • gC idx c := fun idx p c ↦ Finsupp.ext fun x ↦ by
    simp only [gC, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm (ιPoly p),
      mul_comm p]
    exact mapMvPolyAdd'_mul_map_castHom _ (fun a r ↦ (b.coord idx).map_smul a r) (c x) p
  have hf_diff : ∀ c, fC (G.unblockedDifferential (ZMod 2) c) = G.unblockedDifferential K (fC c) :=
    fun c ↦ Finsupp.ext fun y ↦ by
      simp only [fC, Finsupp.mapRange_apply, GridDiagram.unblockedDifferential_apply_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [map_mul, Finsupp.mapRange_apply, map_castHom_unblockedCoefficient']
  have hg_diff : ∀ idx c,
      gC idx (G.unblockedDifferential K c) = G.unblockedDifferential (ZMod 2) (gC idx c) :=
    fun idx c ↦ Finsupp.ext fun y ↦ by
      simp only [gC, Finsupp.mapRange_apply, GridDiagram.unblockedDifferential_apply_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← map_castHom_unblockedCoefficient' G K x y,
          mapMvPolyAdd'_mul_map_castHom _ (fun a r ↦ (b.coord idx).map_smul a r),
          Finsupp.mapRange_apply]
  let _ := hG.unblockedHomologyModule (ZMod 2); let _ := hG.unblockedHomologyModule K
  let i0 : Fin n :=
    ⟨0, by have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega⟩
  have hiff := hG.torsionOrder_le_iff K (hG.torsionOrder (ZMod 2))
  dsimp only at hiff; rw [hiff, Module.isXPowTorsionBoundedBy_iff]
  intro y hy; obtain ⟨z, rfl⟩ := G.unblockedHomologyClass_surjective K y
  have htorK := (hG.hasBoundedXPowTorsion_unblockedHomology K).hasXPowTorsion_of_mem_torsion hy
  let M := Module.polyTorsionElemOrder K (G.unblockedHomologyClass K z)
  obtain ⟨uM, huM⟩ := (X_pow_smul_unblockedHomologyClass_eq_zero_iff' hG K i0 M z).mp
    (Module.X_pow_polyTorsionElemOrder_smul htorK)
  have hrecon : ∀ idx, ∃ w : GridChainMinus (ZMod 2) n, G.unblockedDifferential (ZMod 2) w =
      (MvPolynomial.X i0 : MvPolynomial (Fin n) (ZMod 2)) ^ hG.torsionOrder (ZMod 2) •
        gC idx z.1 := by
    intro idx
    let z2 : LinearMap.ker (G.unblockedDifferential (ZMod 2)) := ⟨gC idx z.1, by
      rw [LinearMap.mem_ker, ← hg_diff, LinearMap.mem_ker.mp z.2]
      exact Finsupp.mapRange_zero⟩
    have htor2 : G.unblockedHomologyClass (ZMod 2) z2 ∈
        Submodule.torsion (Polynomial (ZMod 2)) (G.unblockedHomology (ZMod 2)) :=
      Module.HasXPowTorsion.mem_torsion (Module.hasXPowTorsion_iff.mpr ⟨M,
        (X_pow_smul_unblockedHomologyClass_eq_zero_iff' hG (ZMod 2) i0 M z2).mpr ⟨gC idx uM, by
          rw [← hg_diff, huM, show (MvPolynomial.X i0 : MvPolynomial (Fin n) K) ^ M =
              ιPoly ((MvPolynomial.X i0 : MvPolynomial (Fin n) (ZMod 2)) ^ M) by simp [ιPoly],
            hg_smul]⟩⟩)
    have hiff2 := hG.torsionOrder_le_iff (ZMod 2) (hG.torsionOrder (ZMod 2))
    dsimp only at hiff2
    exact (X_pow_smul_unblockedHomologyClass_eq_zero_iff' hG (ZMod 2) i0
      (hG.torsionOrder (ZMod 2)) z2).mp
        (Module.isXPowTorsionBoundedBy_iff.mp (hiff2.mp le_rfl) _ htor2)
  choose w hw using hrecon
  let supp := z.1.support.biUnion fun x ↦
    (z.1 x).support.biUnion fun d ↦ (b.repr ((z.1 x).coeff d)).support
  have hsum_z : ∑ idx ∈ supp,
      (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (gC idx z.1) = z.1 := by
    refine Finsupp.ext fun x ↦ MvPolynomial.ext _ _ fun d ↦ ?_
    rw [Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]
    have hterm : ∀ idx,
        (((MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (gC idx z.1)) x).coeff d =
          (b.repr ((z.1 x).coeff d) idx) • b idx := fun idx ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_C_mul]
      simp only [fC, Finsupp.mapRange_apply]
      rw [MvPolynomial.coeff_map]
      change b idx * ZMod.castHom dvd_rfl K (b.repr ((z.1 x).coeff d) idx) = _
      rw [mul_comm, Algebra.smul_def]; rfl
    simp_rw [hterm]
    by_cases hx : x ∈ z.1.support
    · by_cases hd : d ∈ (z.1 x).support
      · have hsub : (b.repr ((z.1 x).coeff d)).support ⊆ supp :=
          (Finset.subset_biUnion_of_mem (u := fun d' ↦ (b.repr ((z.1 x).coeff d')).support)
            hd).trans (Finset.subset_biUnion_of_mem
              (u := fun x' ↦ (z.1 x').support.biUnion fun d' ↦ (b.repr ((z.1 x').coeff d')).support)
              hx)
        rw [← Finset.sum_subset hsub fun idx _ hni ↦ by
          rw [Finsupp.notMem_support_iff.mp hni, zero_smul]]
        have hlin := b.linearCombination_repr ((z.1 x).coeff d)
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
        exact hlin
      · rw [MvPolynomial.notMem_support_iff.mp hd]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
    · rw [Finsupp.notMem_support_iff.mp hx, AddMonoidAlgebra.coeff_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
  refine (X_pow_smul_unblockedHomologyClass_eq_zero_iff' hG K i0
    (hG.torsionOrder (ZMod 2)) z).mpr
      ⟨∑ idx ∈ supp, (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (w idx), ?_⟩
  rw [map_sum]
  calc ∑ idx ∈ supp, G.unblockedDifferential K
        ((MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (w idx))
      = ∑ idx ∈ supp, (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) •
          ((MvPolynomial.X i0 : MvPolynomial (Fin n) K) ^ hG.torsionOrder (ZMod 2) •
            fC (gC idx z.1)) := Finset.sum_congr rfl fun idx _ ↦ by
          rw [map_smul, ← hf_diff, hw idx, hf_smul]; simp [ιPoly]
    _ = (MvPolynomial.X i0 : MvPolynomial (Fin n) K) ^ hG.torsionOrder (ZMod 2) •
          ∑ idx ∈ supp, (MvPolynomial.C (b idx) : MvPolynomial (Fin n) K) • fC (gC idx z.1) := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    _ = (MvPolynomial.X i0 : MvPolynomial (Fin n) K) ^ hG.torsionOrder (ZMod 2) • z.1 := by
          rw [hsum_z]

/-- **Universal-coefficient invariance of knot-link torsion order**: for every knot grid link `L`
and every field `K` of characteristic two, `hL.torsionOrder K = hL.torsionOrder (ZMod 2)`. -/
theorem GridLink.IsKnot.torsionOrder_eq_torsionOrder_zmod_two {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hL.torsionOrder K = hL.torsionOrder (ZMod 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨n, G⟩, rfl⟩ := L.exists_gridDiagram
  rw [torsionOrder_toGridLink, torsionOrder_toGridLink]
  exact ((GridLink.isKnot_toGridLink G).mp hL).torsionOrder_eq_torsionOrder_zmod_two K

end UniversalCoeffTorsion

/-! ### Bigraded `GH~ ≅ G-hat ⊗ W^{n-1}` and marking-swap Alexander symmetry -/

section BigradedStabilizationAndSwap

/-- **Bidegree `(-1, -1)` of `X`-marking homotopies**: for every odd-component grid diagram `G`
and column `k`, `G.1.XHomotopy R k` lowers the `(O-Maslov, Alexander)` bidegree by `(1, 1)`. -/
theorem OddComponentGridDiagram.XHomotopy_mem_bigradedChainMinusPiece {n : ℕ}
    (G : OddComponentGridDiagram n) {R : Type*} [CommSemiring R] (k : Fin n) {g : ℤ × ℤ}
    {c : GridChainMinus R n} (hc : c ∈ G.bigradedChainMinusPiece R g) :
    G.1.XHomotopy R k c ∈ G.bigradedChainMinusPiece R (g - (1, 1)) := by
  rw [sub_eq_add_neg]
  refine G.matrixMap_mem_bigradedChainMinusPiece_add R G 1 (G.1.XHomotopyCoefficient R k)
    (G.1.XHomotopy R k) (fun c' y ↦ by simp) (-(1, 1)) (fun x y w hw d ↦ ?_) hc
  obtain ⟨r, hr, rfl⟩ := G.1.exists_mem_XHomotopyRectangles_of_mem_support_XHomotopyCoefficient R hw
  obtain ⟨hEmpty, hX⟩ := (G.1.mem_XHomotopyRectangles k r).mp hr
  have hM := G.1.maslovOℤ_sub_two_mul_card_OColumns hEmpty
  have hA := G.alexanderℤ_sub_card_OColumns_eq_sub_card r
  rw [Finset.inter_comm, hX, Finset.card_singleton, Nat.cast_one] at hA
  simpa using G.monomialBidegree_mapDomain_add_sum_eq_add G 1 d (G.1.OColumns r.toGridRectangle)
    (-(1, 1)) (by dsimp only [Prod.fst_neg]; omega) (by dsimp only [Prod.snd_neg]; omega)

private theorem exists_homogeneous_XSmulHomotopy {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (t i : Fin n) :
    ∃ H : GridChainMinus (ZMod 2) n →ₗ[MvPolynomial (Fin n) (ZMod 2)] GridChainMinus (ZMod 2) n,
      (G.unblockedDifferential (ZMod 2) ∘ₗ H + H ∘ₗ G.unblockedDifferential (ZMod 2) =
        (MvPolynomial.X t + MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • LinearMap.id) ∧
      ∀ (g : ℤ × ℤ) {c : GridChainMinus (ZMod 2) n},
        c ∈ hG.toOddComponentGridDiagram.bigradedChainMinusPiece (ZMod 2) g →
        H c ∈ hG.toOddComponentGridDiagram.bigradedChainMinusPiece (ZMod 2) (g - (1, 1)) := by
  obtain ⟨m, hm⟩ := ((G.isKnot_iff_componentPerm_isCycle).mp hG).exists_pow_eq
    (G.componentPerm_apply_ne_self t) (G.componentPerm_apply_ne_self i)
  subst hm
  induction m with
  | zero => exact ⟨0, by simp [CharTwo.add_self_eq_zero], fun _ _ _ ↦ Submodule.zero_mem _⟩
  | succ m ih =>
    obtain ⟨H, hH, hHdeg⟩ := ih
    refine ⟨H + G.XHomotopy (ZMod 2) (G.componentPerm ((G.componentPerm ^ m) t)), ?_,
      fun g c hc ↦ Submodule.add_mem _ (hHdeg g hc)
        (hG.toOddComponentGridDiagram.XHomotopy_mem_bigradedChainMinusPiece _ hc)⟩
    have hk := G.unblockedDifferential_comp_XHomotopy_add_XHomotopy_comp (ZMod 2)
      (G.componentPerm ((G.componentPerm ^ m) t))
    rw [GridDiagram.O_transpose_X_componentPerm] at hk
    rw [pow_succ', Equiv.Perm.mul_apply, LinearMap.comp_add, LinearMap.add_comp,
      add_add_add_comm, hH, hk, ← add_smul]
    congr 1
    calc _ = (MvPolynomial.X ((G.componentPerm ^ m) t) + MvPolynomial.X ((G.componentPerm ^ m) t)) +
          (MvPolynomial.X t + MvPolynomial.X (G.componentPerm ((G.componentPerm ^ m) t))) := by
          abel
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

private lemma coeff_decompose_bigradedChainMinusGrading {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] (g : ℤ × ℤ) (c : GridChainMinus R n) (x : GridState n)
    (e : Fin n →₀ ℕ) :
    ((DirectSum.decompose (G.bigradedChainMinusGrading R).piece c g : GridChainMinus R n) x).coeff
      e = if G.monomialBidegree x e = g then (c x).coeff e else 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_add, hc, hd]; split_ifs <;> simp
  | single y p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [Finsupp.single_add, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, hp, hq]
      split_ifs <;> simp
    | monomial d r =>
      have hm : Finsupp.single y (monomial d r) ∈
          (G.bigradedChainMinusGrading R).piece (G.monomialBidegree y d) := by
        rw [OddComponentGridDiagram.bigradedChainMinusGrading_piece]
        exact G.single_monomial_mem_bigradedChainMinusPiece R y d r
      by_cases hg : G.monomialBidegree y d = g <;>
        [rw [DirectSum.decompose_of_mem_same _ (hg ▸ hm)];
          rw [DirectSum.decompose_of_mem_ne _ hm hg]] <;>
        by_cases hy : y = x <;> by_cases he : d = e <;> simp_all

private lemma isHomogeneous_blockedChains {n : ℕ} (G : OddComponentGridDiagram n)
    (S : Finset (Fin n)) :
    DirectSum.SetLike.IsHomogeneous (G.bigradedChainMinusGrading (ZMod 2)).piece
      ((GridDiagram.blockedChains (ZMod 2) S).restrictScalars (ZMod 2)) := by
  intro g c hc
  rw [Submodule.restrictScalars_mem, GridDiagram.mem_blockedChains_iff] at hc ⊢
  intro x; rw [mem_ideal_span_X_image]; intro e he
  rw [MvPolynomial.mem_support_iff, coeff_decompose_bigradedChainMinusGrading] at he
  split_ifs at he with hdeg
  · exact mem_ideal_span_X_image.mp (hc x) e (MvPolynomial.mem_support_iff.mpr he)
  · exact (he rfl).elim

private noncomputable def partiallyBlockedHomologyGrading {n : ℕ} (G : OddComponentGridDiagram n)
    (S : Finset (Fin n)) :
    InternalGrading (ZMod 2) (G.1.partiallyBlockedHomology S) (ℤ × ℤ) :=
  ((G.bigradedChainMinusGrading (ZMod 2)).quotient
    ((GridDiagram.blockedChains (ZMod 2) S).restrictScalars (ZMod 2))
    (isHomogeneous_blockedChains G S)).homology (r := -(1, 0))
    (LinearMap.isHomogeneous_def.mpr fun g q hq ↦ by
      obtain ⟨c, hc, rfl⟩ := (InternalGrading.mem_quotient_piece_iff _ _ _).mp hq
      rw [OddComponentGridDiagram.bigradedChainMinusGrading_piece] at hc
      refine (InternalGrading.mem_quotient_piece_iff _ _ _).mpr
        ⟨G.1.unblockedDifferential (ZMod 2) c, ?_, rfl⟩
      rw [OddComponentGridDiagram.bigradedChainMinusGrading_piece]
      simpa only [sub_eq_add_neg] using G.unblockedDifferential_mem_bigradedChainMinusPiece hc)
    (LinearMap.mapQ_comp_mapQ_eq_zero _ G.1.restrictScalars_unblockedDifferential_comp_self_eq_zero
      _ _)

private lemma mem_partiallyBlockedHomologyGrading_piece_iff {n : ℕ} (G : OddComponentGridDiagram n)
    (S : Finset (Fin n)) {g : ℤ × ℤ} {y : G.1.partiallyBlockedHomology S} :
    y ∈ (partiallyBlockedHomologyGrading G S).piece g ↔
      ∃ (c : GridChainMinus (ZMod 2) n)
        (_ : c ∈ G.bigradedChainMinusPiece (ZMod 2) g)
        (hc : (G.1.unblockedDifferential (ZMod 2)).restrictScalars (ZMod 2) c ∈
          (GridDiagram.blockedChains (ZMod 2) S).restrictScalars (ZMod 2)),
        LinearMap.quotientHomologyClass G.1.restrictScalars_unblockedDifferential_comp_self_eq_zero
          (G.1.blockedChains_le_comap_unblockedDifferential S) c hc = y := by
  rw [partiallyBlockedHomologyGrading, InternalGrading.mem_homology_piece_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, hc, hcz⟩ := (InternalGrading.mem_quotient_piece_iff _ _ _).mp hz
    rw [OddComponentGridDiagram.bigradedChainMinusGrading_piece] at hc
    have hdiff : (G.1.unblockedDifferential (ZMod 2)).restrictScalars (ZMod 2) c ∈
        (GridDiagram.blockedChains (ZMod 2) S).restrictScalars (ZMod 2) := by
      have hker := z.2; rw [← hcz, Submodule.mk_mem_ker_mapQ_iff] at hker; exact hker
    refine ⟨c, hc, hdiff, ?_⟩
    rw [LinearMap.quotientHomologyClass_def, LinearMap.homologyπ_apply]; congr 1
    exact Subtype.ext hcz
  · rintro ⟨c, hc, hdiff, rfl⟩
    exact ⟨⟨Submodule.Quotient.mk c, (Submodule.mk_mem_ker_mapQ_iff c).mpr hdiff⟩,
      (InternalGrading.mem_quotient_piece_iff _ _ _).mpr
        ⟨c, by rwa [OddComponentGridDiagram.bigradedChainMinusGrading_piece], rfl⟩,
      (LinearMap.homologyπ_apply _ _ _).trans (LinearMap.quotientHomologyClass_def _ _ _).symm⟩

private lemma finrank_piece_eq_of_homogeneous_equiv {F M N : Type*} [Field F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] (GM : InternalGrading F M (ℤ × ℤ))
    (GN : InternalGrading F N (ℤ × ℤ)) (e : M ≃ₗ[F] N)
    (he : ∀ g x, x ∈ GM.piece g → e x ∈ GN.piece g) (g : ℤ × ℤ) :
    Module.finrank F (GM.piece g) = Module.finrank F (GN.piece g) := by
  have hhom : LinearMap.IsHomogeneous e.toLinearMap GM.piece GN.piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by simpa using he p x hx
  have hsymm := hhom.linearEquiv_symm (e := e)
  have hmap : (GM.piece g).map e.toLinearMap = GN.piece g := le_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact he g x hx)
    (fun y hy ↦ ⟨e.symm y, by simpa using hsymm.map_mem hy, e.apply_symm_apply y⟩)
  rw [← hmap, LinearEquiv.finrank_map_eq]

private noncomputable def prodGrading {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (GM : InternalGrading F M (ℤ × ℤ))
    (GN : InternalGrading F N (ℤ × ℤ)) : InternalGrading F (M × N) (ℤ × ℤ) where
  piece p := (GM.piece p).prod (GN.piece p)
  isInternal := by
    classical
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro p; rw [Submodule.disjoint_def]; rintro ⟨a, b⟩ ⟨ha, hb⟩ hmem
      have hfst : (⨆ q ≠ p, (GM.piece q).prod (GN.piece q)).map (LinearMap.fst F M N) ≤
          ⨆ q ≠ p, GM.piece q := by
        simp only [Submodule.map_iSup, iSup_le_iff]
        rintro q hqp _ ⟨⟨u, _⟩, ⟨hu, _⟩, rfl⟩
        exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hqp hu)
      have hsnd : (⨆ q ≠ p, (GM.piece q).prod (GN.piece q)).map (LinearMap.snd F M N) ≤
          ⨆ q ≠ p, GN.piece q := by
        simp only [Submodule.map_iSup, iSup_le_iff]
        rintro q hqp _ ⟨⟨_, v⟩, ⟨_, hv⟩, rfl⟩
        exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hqp hv)
      exact Prod.ext
        (Submodule.disjoint_def.mp (iSupIndep_def.mp GM.isInternal.submodule_iSupIndep p) a ha
          (hfst (Submodule.mem_map_of_mem hmem)))
        (Submodule.disjoint_def.mp (iSupIndep_def.mp GN.isInternal.submodule_iSupIndep p) b hb
          (hsnd (Submodule.mem_map_of_mem hmem)))
    · refine Submodule.eq_top_iff'.mpr fun ⟨a, b⟩ ↦ ?_
      have ha : (a, (0 : N)) ∈ ⨆ p, (GM.piece p).prod (GN.piece p) := by
        rw [← DirectSum.sum_support_decompose GM.piece a, show (∑ p ∈ _, _, (0 : N)) =
          ∑ p ∈ (DirectSum.decompose GM.piece a).support, ((DirectSum.decompose GM.piece a p : M),
            (0 : N)) from Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum]; simp)]
        exact Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p
          ⟨(DirectSum.decompose GM.piece a p).2, Submodule.zero_mem _⟩
      have hb : ((0 : M), b) ∈ ⨆ p, (GM.piece p).prod (GN.piece p) := by
        rw [← DirectSum.sum_support_decompose GN.piece b, show ((0 : M), ∑ p ∈ _, _) =
          ∑ p ∈ (DirectSum.decompose GN.piece b).support, ((0 : M),
            (DirectSum.decompose GN.piece b p : N)) from
            Prod.ext (by rw [Prod.fst_sum]; simp) (by rw [Prod.snd_sum])]
        exact Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p
          ⟨Submodule.zero_mem _, (DirectSum.decompose GN.piece b p).2⟩
      simpa using Submodule.add_mem _ ha hb

private noncomputable def homogeneousPartiallyBlockedInsertEquiv {n : ℕ} {G : GridDiagram n}
    {S : Finset (Fin n)} {i t : Fin n} (hiS : i ∈ S) (htS : t ∉ S)
    (H : GridChainMinus (ZMod 2) n →ₗ[MvPolynomial (Fin n) (ZMod 2)] GridChainMinus (ZMod 2) n)
    (hH : G.unblockedDifferential (ZMod 2) ∘ₗ H + H ∘ₗ G.unblockedDifferential (ZMod 2) =
      (MvPolynomial.X t + MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • LinearMap.id) :
    (G.partiallyBlockedHomology S × G.partiallyBlockedHomology S) ≃ₗ[ZMod 2]
      G.partiallyBlockedHomology (insert t S) :=
  LinearMap.quotientHomologyProdEquiv (h := H.restrictScalars (ZMod 2))
    (v := DistribSMul.toLinearMap (ZMod 2) (GridChainMinus (ZMod 2) n) (MvPolynomial.X t))
    G.restrictScalars_unblockedDifferential_comp_self_eq_zero
    (G.blockedChains_le_comap_unblockedDifferential S)
    (G.blockedChains_le_comap_unblockedDifferential (insert t S))
    (GridDiagram.blockedChains_mono (Finset.subset_insert t S))
    (fun m ↦ GridDiagram.X_smul_mem_blockedChains (Finset.mem_insert_self t S) m)
    (fun _ hx ↦ GridDiagram.exists_sub_X_smul_mem_blockedChains hx)
    (fun _ hm ↦ GridDiagram.map_mem_blockedChains _ hm)
    (fun m ↦ (G.unblockedDifferential (ZMod 2)).map_smul _ m)
    (fun _ hm ↦ GridDiagram.mem_blockedChains_of_X_smul_mem htS hm)
    (fun m ↦ by
      have hm := LinearMap.congr_fun hH m
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, add_smul] at hm
      simp only [LinearMap.restrictScalars_apply, DistribSMul.toLinearMap_apply,
        Submodule.restrictScalars_mem]
      rw [hm, add_sub_cancel_left]
      exact GridDiagram.X_smul_mem_blockedChains hiS m)

private lemma homogeneousPartiallyBlockedInsertEquiv_mk {n : ℕ} {G : GridDiagram n}
    {S : Finset (Fin n)} {i t : Fin n} (hiS : i ∈ S) (htS : t ∉ S)
    (H : GridChainMinus (ZMod 2) n →ₗ[MvPolynomial (Fin n) (ZMod 2)] GridChainMinus (ZMod 2) n)
    (hH : G.unblockedDifferential (ZMod 2) ∘ₗ H + H ∘ₗ G.unblockedDifferential (ZMod 2) =
      (MvPolynomial.X t + MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • LinearMap.id)
    (a b : GridChainMinus (ZMod 2) n)
    (ha : (G.unblockedDifferential (ZMod 2)).restrictScalars (ZMod 2) a ∈
      (GridDiagram.blockedChains (ZMod 2) S).restrictScalars (ZMod 2))
    (hb : (G.unblockedDifferential (ZMod 2)).restrictScalars (ZMod 2) b ∈
      (GridDiagram.blockedChains (ZMod 2) S).restrictScalars (ZMod 2)) :
    homogeneousPartiallyBlockedInsertEquiv hiS htS H hH
        (LinearMap.quotientHomologyClass G.restrictScalars_unblockedDifferential_comp_self_eq_zero
            (G.blockedChains_le_comap_unblockedDifferential S) a ha,
          LinearMap.quotientHomologyClass G.restrictScalars_unblockedDifferential_comp_self_eq_zero
            (G.blockedChains_le_comap_unblockedDifferential S) b hb) =
      LinearMap.quotientHomologyClass G.restrictScalars_unblockedDifferential_comp_self_eq_zero
        (G.blockedChains_le_comap_unblockedDifferential (insert t S)) (a + H b) (by
          have hm := LinearMap.congr_fun hH b
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearMap.id_apply, add_smul] at hm
          simp only [LinearMap.restrictScalars_apply, Submodule.restrictScalars_mem, map_add,
            eq_sub_of_add_eq hm]
          have hS := GridDiagram.blockedChains_mono (R := ZMod 2) (Finset.subset_insert t S)
          exact add_mem (hS ha) (sub_mem (add_mem
            (GridDiagram.X_smul_mem_blockedChains (Finset.mem_insert_self t S) b)
            (hS (GridDiagram.X_smul_mem_blockedChains hiS b)))
            (hS (GridDiagram.map_mem_blockedChains _ hb)))) := by
  rw [homogeneousPartiallyBlockedInsertEquiv, LinearMap.quotientHomologyClass_def,
    LinearMap.quotientHomologyClass_def, LinearMap.quotientHomologyClass_def]
  exact (LinearMap.quotientHomologyProdEquiv_mk _ _ _ _ _ _ _ _ _ _ a b ha hb).trans rfl

private lemma partiallyBlockedHomology_finrank_insert {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    {i t : Fin n} {S : Finset (Fin n)} (hiS : i ∈ S) (htS : t ∉ S)
    [Module.Finite (ZMod 2) (G.partiallyBlockedHomology S)] (g : ℤ × ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Module.finrank (ZMod 2)
        ((partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram (insert t S)).piece g) =
      Module.finrank (ZMod 2)
        ((partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram S).piece g) +
      Module.finrank (ZMod 2)
        ((partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram S).piece (g + (1, 1))) := by
  dsimp only; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH, hHdeg⟩ := exists_homogeneous_XSmulHomotopy hG t i
  let GM := partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram S
  have hEq := finrank_piece_eq_of_homogeneous_equiv (prodGrading GM (GM.shift (1, 1)))
    (partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram (insert t S))
    (homogeneousPartiallyBlockedInsertEquiv hiS htS H hH)
    (fun k ⟨a, b⟩ ⟨ha, hb⟩ ↦ by
      rw [InternalGrading.shift_piece] at hb
      obtain ⟨ca, hca, hda, rfl⟩ :=
        (mem_partiallyBlockedHomologyGrading_piece_iff hG.toOddComponentGridDiagram S).mp ha
      obtain ⟨cb, hcb, hdb, rfl⟩ :=
        (mem_partiallyBlockedHomologyGrading_piece_iff hG.toOddComponentGridDiagram S).mp hb
      refine (mem_partiallyBlockedHomologyGrading_piece_iff hG.toOddComponentGridDiagram
        (insert t S)).mpr
        ⟨ca + H cb, Submodule.add_mem _ hca (by simpa using hHdeg (k + (1, 1)) hcb), _,
          (homogeneousPartiallyBlockedInsertEquiv_mk hiS htS H hH ca cb hda hdb).symm⟩) g
  rw [← hEq]
  change Module.finrank (ZMod 2) ((GM.piece g).prod ((GM.shift (1, 1)).piece g)) = _
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, InternalGrading.shift_piece]

private lemma partiallyBlockedHomology_finrank_singleton {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (i : Fin n) (g : ℤ × ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Module.finrank (ZMod 2)
        ((partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram {i}).piece g) =
      (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i).coeff g := by
  dsimp only; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Go := hG.toOddComponentGridDiagram
  rw [GridDiagram.IsKnot.coeff_bigradedSimplyBlockedHomologyPoincareSeries,
    ← OddComponentGridDiagram.bigradedHatHomologyGrading_piece]
  refine finrank_piece_eq_of_homogeneous_equiv (partiallyBlockedHomologyGrading Go {i})
    (Go.bigradedHatHomologyGrading (ZMod 2) i) (hG.partiallyBlockedHomologySingletonEquiv i)
    (fun k x hx ↦ ?_) g
  obtain ⟨c, hc, hdiff, rfl⟩ := (mem_partiallyBlockedHomologyGrading_piece_iff Go {i}).mp hx
  rw [OddComponentGridDiagram.bigradedHatHomologyGrading_piece,
    LinearMap.quotientHomologyClass_def, hG.partiallyBlockedHomologySingletonEquiv_mk i c hdiff]
  refine Go.oneVariableSpecializationHomologyClass_mem_bigradedHatHomologyPiece (ZMod 2) i ?_
  have hspec := Go.simplyBlockedSpecialization_mem_bigradedChainHatPiece i hc
  rwa [show (Go.1.simplyBlockedChainEquiv (ZMod 2) i)
    ((G.simplyBlockedChainEquiv (ZMod 2) i).symm (simplyBlockedSpecialization (ZMod 2) i c)) =
      simplyBlockedSpecialization (ZMod 2) i c from LinearEquiv.apply_symm_apply _ _]

private lemma partiallyBlockedHomology_finrank_univ {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (g : ℤ × ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Module.finrank (ZMod 2)
        ((partiallyBlockedHomologyGrading hG.toOddComponentGridDiagram Finset.univ).piece g) =
      hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries.coeff g := by
  dsimp only; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Go := hG.toOddComponentGridDiagram
  rw [OddComponentGridDiagram.coeff_bigradedFullyBlockedHomologyPoincareSeries,
    ← OddComponentGridDiagram.bigradedFullyBlockedHomologyGrading_piece]
  refine finrank_piece_eq_of_homogeneous_equiv (partiallyBlockedHomologyGrading Go Finset.univ)
    Go.bigradedFullyBlockedHomologyGrading G.partiallyBlockedHomologyUnivEquiv
    (fun k x hx ↦ ?_) g
  obtain ⟨c, hc, hdiff, rfl⟩ :=
    (mem_partiallyBlockedHomologyGrading_piece_iff Go Finset.univ).mp hx
  rw [OddComponentGridDiagram.bigradedFullyBlockedHomologyGrading_piece,
    LinearMap.quotientHomologyClass_def, G.partiallyBlockedHomologyUnivEquiv_mk c hdiff]
  refine (Go.mem_bigradedFullyBlockedHomologyPiece_iff_exists (g := k)).mpr ⟨_, ?_, rfl⟩
  refine ⟨Go.bigradedChainProjection (ZMod 2) k
    (c.mapRange MvPolynomial.constantCoeff (map_zero _)), Finsupp.ext fun s ↦ ?_⟩
  rw [Go.bigradedChainInclusion_apply]
  by_cases hs : Go.bidegree s = k
  · simp [hs]
  · simp only [hs, ↓reduceDIte, Finsupp.mapRange_apply]; by_contra hne
    have h0 : (0 : Fin n →₀ ℕ) ∈ (c s).support := by
      rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq]
      exact fun h ↦ hne h.symm
    exact hs (by simpa using (Go.mem_bigradedChainMinusPiece.mp hc) s 0 h0)

/-- **Bigraded stabilization `GH~ ≅ G-hat ⊗ W^{n-1}` (Ozsváth--Stipsicz--Szabó Prop. 4.6.13)**:
for every knot grid diagram `G` of size `n` and every column `i : Fin n`, the bigraded Poincaré
series of fully blocked grid homology over `ZMod 2` equals the simply blocked Poincaré series
multiplied by `Bigraded.W ^ (n - 1)`. -/
theorem GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_simplyBlocked_mul_W_pow
    {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries =
      hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i * Bigraded.W ^ (n - 1) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Go := hG.toOddComponentGridDiagram
  have hfin : ∀ T : Finset (Fin n), i ∉ T →
      Module.Finite (ZMod 2) (G.partiallyBlockedHomology (insert i T)) := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro _; rw [LawfulSingleton.insert_empty_eq]
      have _ := hG.finite_restrictScalars_simplyBlockedHomology (ZMod 2) i
      exact Module.Finite.equiv (hG.partiallyBlockedHomologySingletonEquiv i).symm
    | insert t T htT ih =>
      intro hiT
      have hit : i ≠ t := fun h ↦ hiT (h ▸ Finset.mem_insert_self t T)
      have _ := ih (fun h ↦ hiT (Finset.mem_insert_of_mem h))
      rw [Finset.insert_comm]
      exact Module.Finite.equiv (hG.partiallyBlockedHomologyInsertEquiv
        (Finset.mem_insert_self i T) (by simp [Ne.symm hit, htT]))
  have hind : ∀ T : Finset (Fin n), i ∉ T → ∀ g : ℤ × ℤ,
      Module.finrank (ZMod 2) ((partiallyBlockedHomologyGrading Go (insert i T)).piece g) =
        (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i * Bigraded.W ^ T.card).coeff g :=
    by
      intro T; induction T using Finset.induction_on with
      | empty =>
        intro _ g; rw [LawfulSingleton.insert_empty_eq, Finset.card_empty, pow_zero, mul_one]
        exact partiallyBlockedHomology_finrank_singleton hG i g
      | insert t T htT ih =>
        intro hiT g
        have hit : i ≠ t := fun h ↦ hiT (h ▸ Finset.mem_insert_self t T)
        have hiT' : i ∉ T := fun h ↦ hiT (Finset.mem_insert_of_mem h)
        have _ := hfin T hiT'
        rw [Finset.insert_comm, partiallyBlockedHomology_finrank_insert hG
            (Finset.mem_insert_self i T) (by simp [Ne.symm hit, htT]) g,
          ih hiT' g, ih hiT' (g + (1, 1)),
          Finset.card_insert_of_notMem htT, pow_succ, ← mul_assoc, Bigraded.coeff_mul_W]
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
  have hT := hind (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ) g
  rw [Finset.insert_erase (Finset.mem_univ i), Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, partiallyBlockedHomology_finrank_univ hG g] at hT
  exact hT

/-- Swapping `O`- and `X`-markings on a grid diagram with an odd number of components. -/
abbrev OddComponentGridDiagram.swapMarkings {n : ℕ} (G : OddComponentGridDiagram n) :
    OddComponentGridDiagram n :=
  ⟨G.1.swapMarkings, by rw [GridDiagram.componentCount_swapMarkings]; exact G.2⟩

/-- The underlying diagram of `G.swapMarkings` is `G.1.swapMarkings`. -/
@[simp]
theorem OddComponentGridDiagram.val_swapMarkings {n : ℕ} (G : OddComponentGridDiagram n) :
    G.swapMarkings.1 = G.1.swapMarkings := (rfl)

/-- Swapping markings is an involution on odd-component grid diagrams. -/
@[simp]
theorem OddComponentGridDiagram.swapMarkings_swapMarkings {n : ℕ} (G : OddComponentGridDiagram n) :
    G.swapMarkings.swapMarkings = G :=
  Subtype.ext G.1.swapMarkings_swapMarkings

private def swapBidegree (n : ℕ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun g := (g.1 - 2 * g.2 - ((n : ℤ) - 1), -g.2 - ((n : ℤ) - 1))
  invFun g := (g.1 - 2 * g.2 - ((n : ℤ) - 1), -g.2 - ((n : ℤ) - 1))
  left_inv g := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_inv g := Prod.ext (by dsimp only; ring) (by dsimp only; ring)

@[simp]
private lemma swapBidegree_apply_apply (n : ℕ) (g : ℤ × ℤ) :
    swapBidegree n (swapBidegree n g) = g :=
  (swapBidegree n).left_inv g

private lemma bidegree_swapMarkings {n : ℕ} (G : OddComponentGridDiagram n) (x : GridState n) :
    G.swapMarkings.bidegree x = swapBidegree n (G.bidegree x) := by
  have h2a := G.two_mul_alexanderℤ x
  have h2as := G.swapMarkings.two_mul_alexanderℤ x
  have has := G.1.alexanderTwoℤ_swapMarkings x
  have hdef := G.1.alexanderTwoℤ_def x
  refine Prod.ext ?_ ?_
  · simp only [OddComponentGridDiagram.bidegree_fst, GridDiagram.maslovOℤ_swapMarkings,
      swapBidegree, Equiv.coe_fn_mk, OddComponentGridDiagram.bidegree_snd]; omega
  · simp only [OddComponentGridDiagram.bidegree_snd, swapBidegree, Equiv.coe_fn_mk]
    rw [OddComponentGridDiagram.val_swapMarkings] at h2as; omega

/-- **Marking-swap bidegree involution on `GH~`**: swapping `O`- and `X`-markings transforms
bidegree `(m, a)` of fully blocked grid homology to `(m - 2a - (n - 1), -a - (n - 1))`. -/
theorem OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_swapMarkings_coeff
    {n : ℕ} (G : OddComponentGridDiagram n) (m a : ℤ) :
    G.swapMarkings.bigradedFullyBlockedHomologyPoincareSeries.coeff (m, a) =
      G.bigradedFullyBlockedHomologyPoincareSeries.coeff
        (m - 2 * a - ((n : ℤ) - 1), -a - ((n : ℤ) - 1)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinter : ∀ c : GridChain (ZMod 2) n,
      G.1.swapMarkings.fullyBlockedDifferential (LinearEquiv.refl (ZMod 2) _ c) =
        LinearEquiv.refl (ZMod 2) _ (G.1.fullyBlockedDifferential c) := fun c ↦ by
    simp [GridDiagram.fullyBlockedDifferential_swapMarkings]
  let e := G.1.fullyBlockedHomologyEquivOfIntertwining G.1.swapMarkings
    (LinearEquiv.refl (ZMod 2) _) hinter
  have hmap : ∀ g : ℤ × ℤ,
      (G.bigradedFullyBlockedHomologyPiece g).map e.toLinearMap =
        G.swapMarkings.bigradedFullyBlockedHomologyPiece (swapBidegree n g) := by
    intro g
    have hchain : ∀ (c : GridChain (ZMod 2) n),
        c ∈ LinearMap.range (G.bigradedChainInclusion (ZMod 2) g) ↔
          c ∈ LinearMap.range (G.swapMarkings.bigradedChainInclusion (ZMod 2) (swapBidegree n g)) :=
      fun c ↦ by
        have hbi : ∀ x, G.swapMarkings.bidegree x = swapBidegree n g ↔ G.bidegree x = g :=
          fun x ↦ by rw [bidegree_swapMarkings, (swapBidegree n).injective.eq_iff]
        constructor <;> rintro ⟨w, rfl⟩
        · refine ⟨G.swapMarkings.bigradedChainProjection (ZMod 2) (swapBidegree n g)
            (G.bigradedChainInclusion (ZMod 2) g w), Finsupp.ext fun x ↦ ?_⟩
          rw [G.swapMarkings.bigradedChainInclusion_apply, G.bigradedChainInclusion_apply]
          by_cases hx : G.bidegree x = g
          · simp [hx, (hbi x).mpr hx]
          · simp [hx, mt (hbi x).mp hx]
        · refine ⟨G.bigradedChainProjection (ZMod 2) g
            (G.swapMarkings.bigradedChainInclusion (ZMod 2) (swapBidegree n g) w),
            Finsupp.ext fun x ↦ ?_⟩
          rw [G.bigradedChainInclusion_apply, G.swapMarkings.bigradedChainInclusion_apply]
          by_cases hx : G.bidegree x = g
          · simp [hx, (hbi x).mpr hx]
          · simp [hx, mt (hbi x).mp hx]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (G.mem_bigradedFullyBlockedHomologyPiece_iff_exists (g := g)).mp hy
      change e (Submodule.Quotient.mk z) ∈ _
      rw [show e (Submodule.Quotient.mk z) = _ from
        G.1.fullyBlockedHomologyEquivOfIntertwining_apply_mk G.1.swapMarkings _ hinter z]
      refine (G.swapMarkings.mem_bigradedFullyBlockedHomologyPiece_iff_exists
        (g := swapBidegree n g)).mpr ⟨_, ?_, rfl⟩
      rw [G.1.fullyBlockedCyclesEquivOfIntertwining_apply]; exact (hchain z.1).mp hz
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := (G.swapMarkings.mem_bigradedFullyBlockedHomologyPiece_iff_exists
        (g := swapBidegree n g)).mp hy
      refine ⟨e.symm (Submodule.Quotient.mk z), ?_, e.apply_symm_apply _⟩
      rw [show e.symm (Submodule.Quotient.mk z) = _ from
        G.1.fullyBlockedHomologyEquivOfIntertwining_symm_apply_mk G.1.swapMarkings _ hinter z]
      refine (G.mem_bigradedFullyBlockedHomologyPiece_iff_exists (g := g)).mpr ⟨_, ?_, rfl⟩
      rw [G.1.fullyBlockedCyclesEquivOfIntertwining_symm_apply]; exact (hchain z.1).mpr hz
  rw [OddComponentGridDiagram.coeff_bigradedFullyBlockedHomologyPoincareSeries,
    OddComponentGridDiagram.coeff_bigradedFullyBlockedHomologyPoincareSeries]
  have h := hmap (swapBidegree n (m, a))
  rw [swapBidegree_apply_apply] at h; rw [← h, LinearEquiv.finrank_map_eq]; rfl

/-- **Marking-swap Alexander-slice symmetry on `GH~`**: swapping `O`- and `X`-markings reflects
the Alexander slice dimension of `GH~` by `a ↦ -a - (n - 1)`. -/
theorem OddComponentGridDiagram.alexanderDim_fullyBlocked_swapMarkings {n : ℕ}
    (G : OddComponentGridDiagram n) (a : ℤ) :
    Bigraded.alexanderDim G.swapMarkings.bigradedFullyBlockedHomologyPoincareSeries a =
      Bigraded.alexanderDim G.bigradedFullyBlockedHomologyPoincareSeries (-a - ((n : ℤ) - 1)) := by
  refine Bigraded.alexanderDim_eq_of_coeff_equiv (swapBidegree n) ?_ ?_
  · rintro ⟨m, b⟩
    exact G.bigradedFullyBlockedHomologyPoincareSeries_swapMarkings_coeff m b
  · intro g
    simp only [swapBidegree, Equiv.coe_fn_mk]
    omega

private lemma alexanderDim_mul_W_pow_eq_zero_iff (P : Bigraded.Series) (k : ℕ) (a : ℤ) :
    Bigraded.alexanderDim (P * Bigraded.W ^ k) a = 0 ↔
      ∀ j : ℕ, j ≤ k → Bigraded.alexanderDim P (a + (j : ℤ)) = 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Bigraded.alexanderDim_mul_W, Nat.add_eq_zero_iff, ih a, ih (a + 1)]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ h j (by omega), fun j hj ↦ by
      rw [show a + 1 + (j : ℤ) = a + ((j + 1 : ℕ) : ℤ) by push_cast; omega]
      exact h (j + 1) (by omega)⟩⟩
    rcases j with _ | j
    · exact h1 0 (Nat.zero_le k)
    · rw [show a + ((j + 1 : ℕ) : ℤ) = a + 1 + (j : ℤ) by push_cast; omega]
      exact h2 j (by omega)

/-- **Marking-swap lower Alexander vanishing for `G-hat`**: if the simply blocked homology of
`G.swapMarkings` over `ZMod 2` vanishes above Alexander degree `g`, then the simply blocked
homology of `G` vanishes strictly below `-g`. -/
theorem GridDiagram.IsKnot.alexanderDim_simplyBlocked_eq_zero_of_neg_gt {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (i : Fin n) {g : ℤ}
    (hgt : ∀ b : ℤ, g < b → Bigraded.alexanderDim
      ((G.isKnot_swapMarkings.mpr hG).bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i) b =
        0) :
    ∀ a : ℤ, a < -g →
      Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i) a = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 1 ≤ n := by
    have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega
  intro a ha
  have hQ0 : Bigraded.alexanderDim
      ((G.isKnot_swapMarkings.mpr hG).bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i *
        Bigraded.W ^ (n - 1)) (-a) = 0 :=
    (alexanderDim_mul_W_pow_eq_zero_iff _ (n - 1) (-a)).mpr fun j _ ↦ hgt (-a + j) (by omega)
  have hsw := (G.isKnot_swapMarkings.mpr hG)
    |>.bigradedFullyBlockedHomologyPoincareSeries_eq_simplyBlocked_mul_W_pow i
  rw [← hsw] at hQ0
  have hP0 :=
    (hG.toOddComponentGridDiagram.alexanderDim_fullyBlocked_swapMarkings (-a)).symm.trans hQ0
  rw [hG.bigradedFullyBlockedHomologyPoincareSeries_eq_simplyBlocked_mul_W_pow i,
    alexanderDim_mul_W_pow_eq_zero_iff] at hP0
  simpa [Int.ofNat_sub hn] using hP0 (n - 1) le_rfl

/-- **Marking-swap Alexander negation at total rank `1`**: if `G-hat(G, i; ZMod 2)` has total
dimension `1` and maximal Alexander degree `a₀`, then `G-hat(G.swapMarkings, i; ZMod 2)` has
maximal Alexander degree `-a₀`. -/
theorem GridDiagram.IsKnot.maxAlexanderDegree_swapMarkings_neg_of_totalDim_eq_one {n : ℕ}
    {G : GridDiagram n} (hG : G.IsKnot) (i : Fin n) {a₀ : ℤ}
    (htot : Bigraded.totalDim (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i) = 1)
    (hmax : Bigraded.maxAlexanderDegree
      (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i) = (a₀ : ℤ)) :
    Bigraded.maxAlexanderDegree
      ((G.isKnot_swapMarkings.mpr hG).bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i) =
      ((-a₀ : ℤ) : WithBot ℤ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 1 ≤ n := by
    have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega
  obtain ⟨m₀, a₁, hP_eq⟩ := (Bigraded.totalDim_eq_one_iff _).mp htot
  have ha₁ : a₁ = a₀ := by
    rw [hP_eq, Bigraded.maxAlexanderDegree_single one_ne_zero] at hmax
    exact WithBot.coe_injective hmax
  rw [ha₁] at hP_eq
  let Q := (G.isKnot_swapMarkings.mpr hG).bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i
  rw [← Bigraded.maxAlexanderDegree_mul_W_pow Q (n - 1), Bigraded.maxAlexanderDegree_eq_coe_iff]
  have hsym : ∀ b : ℤ, Bigraded.alexanderDim (Q * Bigraded.W ^ (n - 1)) b =
      Bigraded.alexanderDim
        (AddMonoidAlgebra.single (m₀, a₀) 1 * Bigraded.W ^ (n - 1)) (-b - ((n : ℤ) - 1)) := by
    intro b
    have hsw := (G.isKnot_swapMarkings.mpr hG)
      |>.bigradedFullyBlockedHomologyPoincareSeries_eq_simplyBlocked_mul_W_pow i
    rw [← hsw, hG.toOddComponentGridDiagram.alexanderDim_fullyBlocked_swapMarkings b,
      hG.bigradedFullyBlockedHomologyPoincareSeries_eq_simplyBlocked_mul_W_pow i, hP_eq]
  refine ⟨fun h0 ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hsym (-a₀), alexanderDim_mul_W_pow_eq_zero_iff] at h0
    have h1 := h0 (n - 1) le_rfl
    have heq : - -a₀ - ((n : ℤ) - 1) + ((n - 1 : ℕ) : ℤ) = a₀ := by omega
    rw [heq, Bigraded.alexanderDim_single_self] at h1; exact one_ne_zero h1
  · rw [hsym b, alexanderDim_mul_W_pow_eq_zero_iff]
    intro j hj; rw [Bigraded.alexanderDim_single]; split_ifs with h <;> [omega; rfl]

end BigradedStabilizationAndSwap

end TauCeti
