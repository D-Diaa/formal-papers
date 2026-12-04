module

public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerIteration
public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorPlanarAlgebra

import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.VonNeumannAlgebra.DimensionFunction
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.ConnesAmenableBridge
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.CoxeterMatrixUnits
import PaperLib.Analysis.VonNeumannAlgebra.JonesIndexRigidity
import PaperLib.Analysis.VonNeumannAlgebra.TracialCondExp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Star.StarPolynomial
import TauCeti.Analysis.StarAlgebra.GNS.Bounded

/-!
# Bi-Infinite Temperley–Lieb GNS Tower for Discrete Jones Indices

Constructs the bi-infinite Markov trace on the free $*$-polynomial algebra
$\\mathbb{C}\\langle X_z : z \\in \\mathbb{Z}\\rangle$ at discrete Jones index
$4\\cos^2(\\pi/m)$ ($m \\ge 4$), establishes AFD and Type $\\mathrm{II}_1$ factoriality of
its one-sided subalgebra via Coxeter matrix units and Perron–Frobenius harmonicity, and proves
that the resulting bi-infinite GNS tower realizes subfactor index $[A_1 : A_0] = 4\\cos^2(\\pi/m)$.

## Main declarations

* `PaperLib.VonNeumannAlgebra.exists_biInfiniteTL_jonesSubfactorTower`: existence of a separable
  infinite-dimensional AFD Type $\\mathrm{II}_1$ `JonesSubfactorTower` of index
  $4\\cos^2(\\pi/m)$ ($m \\ge 4$) with non-vanishing Jones projections and genuine subfactor
  index $[A_1 : A_0] = 4\\cos^2(\\pi/m)$.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. **72** (1983), 1–25.
* V. F. R. Jones and V. S. Sunder, *Introduction to Subfactors*, Cambridge Univ. Press, 1997.

All proofs use only standard Lean axioms.
-/

public section

open scoped ENNReal InnerProductSpace InnerProduct ContinuousLinearMap ComplexOrder
  TauCeti.TemperleyLieb Pointwise
open TauCeti VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

/-! ### Section 3: Left-Inclusion Symmetry of Markov Traces -/

section DiscreteConstruction
open TauCeti.TemperleyLieb
private abbrev TLm (m n : ℕ) := TemperleyLieb ℂ (pathLoopParam m : ℂ) n
private abbrev SP := StarPolynomial ℂ ℤ
private abbrev CP (m n : ℕ) := CoxeterPath m n
private abbrev spX (z : ℤ) : SP := StarPolynomial.X z
private noncomputable abbrev pL (m : ℕ) := pathLoopParam m
private noncomputable abbrev pW (m : ℕ) := pathVertexWeight m
private noncomputable def tlShiftIncl {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) :
    TemperleyLieb ℂ δ n →⋆ₐ[ℂ] TemperleyLieb ℂ δ (n + 2) := tlEmbed n 1 (n + 2) (by omega)
private lemma tlShiftIncl_e {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ) (i : Fin (n - 1)) :
    tlShiftIncl (δ := δ) n (e δ i) = e δ ⟨i.1 + 1, by omega⟩ := tlEmbed_e _ i
private lemma tlShiftIncl_eq_strandIncl_comp_leftIncl {δ : ℂ} [Fact (IsSelfAdjoint δ)] (n : ℕ)
    (x : TemperleyLieb ℂ δ n) : tlShiftIncl (δ := δ) n x = strandIncl (tlLeftIncl n x) :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext (F := (tlShiftIncl (δ := δ) n).toAlgHom)
    (G := strandIncl.comp (tlLeftIncl n).toAlgHom) fun i ↦ by
      change tlShiftIncl n (e δ i) = strandIncl (tlLeftIncl n (e δ i))
      rw [tlShiftIncl_e, tlLeftIncl_e, strandIncl_e]; rfl) x
/-! ### Section 4: Bi-Infinite TL GNS Tower via `StarPolynomial ℂ ℤ` -/
private noncomputable def evalStage (m n : ℕ) : SP →⋆ₐ[ℂ] TLm m (2 * n + 2) :=
  StarPolynomial.lift fun z ↦ if h : z.natAbs ≤ n then
    (pL m : ℂ)⁻¹ • e (pL m : ℂ) ⟨(z + n).toNat, by omega⟩ else 0
private lemma evalStage_X_of_le (m : ℕ) {z : ℤ} {n : ℕ} (hn : z.natAbs ≤ n) :
    evalStage m n (spX z) = (pL m : ℂ)⁻¹ • e (pL m : ℂ) ⟨(z + n).toNat, by omega⟩ := by
  simp [evalStage, hn]
private lemma exists_evalStage_hom_eq (m : ℕ) (f : SP →⋆ₐ[ℂ] SP)
    (ψ : ∀ n, TLm m (2 * n + 2) →⋆ₐ[ℂ] TLm m (2 * (n + 1) + 2))
    (hX : ∀ z : ℤ, ∃ N, ∀ n ≥ N, evalStage m (n + 1) (f (spX z)) = ψ n (evalStage m n (spX z)))
    (p : SP) : ∃ N : ℕ, ∀ n ≥ N, evalStage m (n + 1) (f p) = ψ n (evalStage m n p) := by
  induction p using StarPolynomial.induction with
  | algebraMap c => exact ⟨0, fun _ _ ↦ by simp only [AlgHomClass.commutes]⟩
  | X z => exact hX z
  | star_X z => obtain ⟨N, hN⟩ := hX z; exact ⟨N, fun n hn ↦ by simp only [map_star, hN n hn]⟩
  | add _ _ ha hb => obtain ⟨N₁, h₁⟩ := ha; obtain ⟨N₂, h₂⟩ := hb; exact ⟨max N₁ N₂, fun n hn ↦ by
      simp only [map_add, h₁ n (by omega), h₂ n (by omega)]⟩
  | mul _ _ ha hb => obtain ⟨N₁, h₁⟩ := ha; obtain ⟨N₂, h₂⟩ := hb; exact ⟨max N₁ N₂, fun n hn ↦ by
      simp only [map_mul, h₁ n (by omega), h₂ n (by omega)]⟩
private lemma exists_evalStage_coherent (m : ℕ) (p : SP) :
    ∃ N : ℕ, ∀ n ≥ N, evalStage m (n + 1) p = tlShiftIncl (2 * n + 2) (evalStage m n p) :=
  exists_evalStage_hom_eq m (StarAlgHom.id ℂ _) (fun n ↦ tlShiftIncl (2 * n + 2)) (fun z ↦
    ⟨z.natAbs, fun n hn ↦ by
      change evalStage m (n + 1) (spX z) = _
      rw [evalStage_X_of_le m (by omega), evalStage_X_of_le m hn, map_smul, tlShiftIncl_e]
      congr 2; ext; dsimp; omega⟩) p
private lemma pathState_pathRep_tlLeftIncl {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    pathState hm (n + 1) (pathRepCoxeterPathAlgebra hm (n + 1) (tlLeftIncl n x)) =
      pathState hm n (pathRepCoxeterPathAlgebra hm n x) := by
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) hδ)
  have h1 := isMarkovTrace_tlLeftIncl hδ (isMarkovTrace_pathMarkovTrace hm).1 n x
  simp only [pathMarkovTrace_apply] at h1; rw [h1, pow_succ', mul_assoc]
private lemma pathState_pathRep_tlEmbed {m : ℕ} (hm : 3 ≤ m) {n a b : ℕ} (h : n + a ≤ b)
    (x : TLm m n) :
    pathState hm b (pathRepCoxeterPathAlgebra hm b (tlEmbed n a b h x)) =
      pathState hm n (pathRepCoxeterPathAlgebra hm n x) := by
  induction b, h using Nat.le_induction with
  | base => induction a with
    | zero =>
      rw [show tlEmbed n 0 (n + 0) le_rfl x = x from DFunLike.congr_fun
        (TemperleyLieb.hom_ext (F := (tlEmbed n 0 (n + 0) le_rfl).toAlgHom) (G := AlgHom.id ℂ _)
          fun i ↦ by change tlEmbed n 0 n _ (e _ i) = e _ i; rw [tlEmbed_e]; rfl) x]; rfl
    | succ a ih =>
      rw [show tlEmbed n (a + 1) (n + (a + 1)) le_rfl x =
          tlLeftIncl (n + a) (tlEmbed n a (n + a) le_rfl x) from DFunLike.congr_fun
        (TemperleyLieb.hom_ext (F := (tlEmbed n (a + 1) (n + (a + 1)) le_rfl).toAlgHom)
          (G := (tlLeftIncl (n + a)).toAlgHom.comp (tlEmbed n a (n + a) le_rfl).toAlgHom)
          fun i ↦ by
            change tlEmbed n (a + 1) _ _ (e _ i) = tlLeftIncl _ (tlEmbed n a _ _ (e _ i))
            rw [tlEmbed_e, tlEmbed_e, tlLeftIncl_e]; congr 1) x]
      exact (pathState_pathRep_tlLeftIncl hm (n + a) _).trans ih
  | succ b hb ih => cases b with
    | zero =>
      obtain rfl : n = 0 := by omega
      rw [show tlEmbed 0 a 1 (by omega) x = tlLeftIncl 0 (tlEmbed 0 a 0 hb x) from
        DFunLike.congr_fun (TemperleyLieb.hom_ext (F := (tlEmbed 0 a 1 (by omega)).toAlgHom)
          (G := (tlLeftIncl 0).toAlgHom.comp (tlEmbed 0 a 0 hb).toAlgHom) fun i ↦ Fin.elim0 i) x,
        pathState_pathRep_tlLeftIncl hm 0, ih]
    | succ k =>
      rw [show tlEmbed n a (k + 2) (by omega) x = strandIncl (tlEmbed n a (k + 1) hb x) from
        DFunLike.congr_fun (TemperleyLieb.hom_ext (F := (tlEmbed n a (k + 2) (by omega)).toAlgHom)
          (G := strandIncl.comp (tlEmbed n a (k + 1) hb).toAlgHom) fun i ↦ by
            change tlEmbed n a (k + 2) _ (e _ i) = strandIncl (tlEmbed n a (k + 1) _ (e _ i))
            rw [tlEmbed_e, tlEmbed_e, strandIncl_e]; rfl) x, pathState_pathRep_strandIncl, ih]
private lemma pathState_evalStage_eq_of_coherent {m : ℕ} (hm : 3 ≤ m) {p : SP} {N : ℕ}
    (hN : ∀ n ≥ N, evalStage m (n + 1) p = tlShiftIncl (2 * n + 2) (evalStage m n p))
    {k : ℕ} (hk : N ≤ k) :
    pathState hm (2 * k + 2) (pathRepCoxeterPathAlgebra hm (2 * k + 2) (evalStage m k p)) =
      pathState hm (2 * N + 2) (pathRepCoxeterPathAlgebra hm (2 * N + 2) (evalStage m N p)) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [hN k hk, tlShiftIncl_eq_strandIncl_comp_leftIncl, pathState_pathRep_strandIncl]
    exact (pathState_pathRep_tlLeftIncl hm (2 * k + 2) _).trans ih
private noncomputable def biInfTraceFun {m : ℕ} (hm : 3 ≤ m) (p : SP) : ℂ :=
  pathState hm (2 * (exists_evalStage_coherent m p).choose + 2)
    (pathRepCoxeterPathAlgebra hm _ (evalStage m (exists_evalStage_coherent m p).choose p))
private lemma biInfTraceFun_eq_at {m : ℕ} (hm : 3 ≤ m) {p : SP} {n : ℕ}
    (hn : ∀ k ≥ n, evalStage m (k + 1) p = tlShiftIncl (2 * k + 2) (evalStage m k p)) :
    biInfTraceFun hm p =
      pathState hm (2 * n + 2) (pathRepCoxeterPathAlgebra hm (2 * n + 2) (evalStage m n p)) := by
  set N := (exists_evalStage_coherent m p).choose
  rw [biInfTraceFun, ← pathState_evalStage_eq_of_coherent hm
    (exists_evalStage_coherent m p).choose_spec (le_max_left N n),
    pathState_evalStage_eq_of_coherent hm hn (le_max_right N n)]
private noncomputable def biInfTrace {m : ℕ} (hm : 3 ≤ m) :
    TauCeti.StarPositiveFunctional SP where
  toLinearMap :=
    { toFun := biInfTraceFun hm
      map_add' := fun p q ↦ by
        obtain ⟨N₁, h₁⟩ := exists_evalStage_coherent m p
        obtain ⟨N₂, h₂⟩ := exists_evalStage_coherent m q
        have h₁' := fun k (hk : k ≥ max N₁ N₂) ↦ h₁ k (by omega)
        have h₂' := fun k (hk : k ≥ max N₁ N₂) ↦ h₂ k (by omega)
        rw [biInfTraceFun_eq_at hm (n := max N₁ N₂)
            (fun k hk ↦ by simp only [map_add, h₁' k hk, h₂' k hk]),
          biInfTraceFun_eq_at hm h₁', biInfTraceFun_eq_at hm h₂', map_add, map_add, map_add]
      map_smul' := fun c p ↦ by
        obtain ⟨N, hN⟩ := exists_evalStage_coherent m p
        rw [biInfTraceFun_eq_at hm (n := N) (fun k hk ↦ by simp only [map_smul, hN k hk]),
          biInfTraceFun_eq_at hm hN, map_smul, map_smul, map_smul, RingHom.id_apply] }
  square_nonneg := fun p ↦ by
    obtain ⟨N, hN⟩ := exists_evalStage_coherent m p; change 0 ≤ biInfTraceFun hm (star p * p)
    rw [biInfTraceFun_eq_at hm (n := N) (fun k hk ↦ by simp only [map_mul, map_star, hN k hk]),
      map_mul, map_star, map_mul, map_star]
    exact (pathState hm (2 * N + 2)).map_nonneg (star_mul_self_nonneg _)
private abbrev BiInfH {m : ℕ} (hm : 3 ≤ m) := (biInfTrace hm).HilbertGNS
private noncomputable abbrev biInfΩ {m : ℕ} (hm : 3 ≤ m) := (biInfTrace hm).hilbertCyclicVector
private lemma biInfTrace_eq_at {m : ℕ} (hm : 3 ≤ m) {p : SP} {n : ℕ}
    (hn : ∀ k ≥ n, evalStage m (k + 1) p = tlShiftIncl (2 * k + 2) (evalStage m k p)) :
    biInfTrace hm p =
      pathState hm (2 * n + 2) (pathRepCoxeterPathAlgebra hm (2 * n + 2) (evalStage m n p)) :=
  biInfTraceFun_eq_at hm hn
private lemma biInfTrace_one {m : ℕ} (hm : 3 ≤ m) : biInfTrace hm 1 = 1 := by
  rw [biInfTrace_eq_at hm (n := 0) (fun _ _ ↦ by simp), map_one, map_one, pathState_one]
private lemma biInfTrace_mul_comm {m : ℕ} (hm : 3 ≤ m) (p q : SP) :
    biInfTrace hm (p * q) = biInfTrace hm (q * p) := by
  obtain ⟨N₁, h₁⟩ := exists_evalStage_coherent m p; obtain ⟨N₂, h₂⟩ := exists_evalStage_coherent m q
  have h₁' := fun k (hk : k ≥ max N₁ N₂) ↦ h₁ k (by omega)
  have h₂' := fun k (hk : k ≥ max N₁ N₂) ↦ h₂ k (by omega)
  rw [biInfTrace_eq_at hm (n := max N₁ N₂) (fun k hk ↦ by simp only [map_mul, h₁' k hk, h₂' k hk]),
    biInfTrace_eq_at hm (n := max N₁ N₂) (fun k hk ↦ by simp only [map_mul, h₁' k hk, h₂' k hk]),
    map_mul (evalStage m _), map_mul (evalStage m _), pathState_pathRep_mul_comm]
private lemma continuous_leftMul_biInfTrace {m : ℕ} (hm : 3 ≤ m) (a : SP) :
    Continuous ((biInfTrace hm).leftMul a) := by
  have hδ : (pathLoopParam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  refine (biInfTrace hm).continuous_leftMul_of_adjoin_eq_top
    (StarPolynomial.adjoin_range_X (R := ℂ) (ι := ℤ)) ?_ a
  rintro _ ⟨z, rfl⟩; rw [(biInfTrace hm).continuous_leftMul_iff]; refine ⟨1, zero_le_one,
    fun b ↦ ?_⟩
  rw [Complex.ofReal_one, one_pow, one_mul, ← sub_nonneg]
  obtain ⟨Nb, hNb⟩ := exists_evalStage_coherent m b; let N := max z.natAbs Nb
  have hz_coh : ∀ k ≥ N, evalStage m (k + 1) (StarPolynomial.X z) =
      tlShiftIncl _ (evalStage m k (StarPolynomial.X z)) := fun k hk ↦ by
    rw [evalStage_X_of_le m (by omega), evalStage_X_of_le m (by omega), map_smul, tlShiftIncl_e]
    congr 2; ext; dsimp; omega
  have hb_coh := fun k (hk : k ≥ N) ↦ hNb k (by omega)
  rw [biInfTrace_eq_at hm (n := N) (fun k hk ↦ by simp only [map_mul, map_star, hb_coh k hk]),
    biInfTrace_eq_at hm (n := N) (fun k hk ↦ by simp only [map_mul, map_star, hb_coh k hk,
      hz_coh k hk]), ← map_sub]
  set E := pathRepCoxeterPathAlgebra hm (2 * N + 2) (evalStage m N (StarPolynomial.X z))
  set B := pathRepCoxeterPathAlgebra hm (2 * N + 2) (evalStage m N b)
  have he_proj : IsStarProjection E := by
    rw [show E = pathProj m (2 * N + 2) ⟨(z + N).toNat, by omega⟩ by
      dsimp only [E]; rw [evalStage_X_of_le m (le_max_left _ _), map_smul,
        pathRep_e_coxeter_path_algebra, smul_smul, inv_mul_cancel₀ hδ, one_smul]]
    exact (isTLJProjectionFamily_pathProj hm (2 * N + 2)).isStarProjection _
  have hsub : pathRepCoxeterPathAlgebra hm (2 * N + 2) (evalStage m N (star b * b)) -
      pathRepCoxeterPathAlgebra hm (2 * N + 2)
        (evalStage m N (star b * star (StarPolynomial.X z) * StarPolynomial.X z * b)) =
      star ((1 - E) * B) * ((1 - E) * B) := by
    simp only [map_mul, map_star]
    change star B * B - star B * star E * E * B = star ((1 - E) * B) * ((1 - E) * B)
    have hEEB : E * (E * B) = E * B := by rw [← mul_assoc, he_proj.isIdempotentElem.eq]
    have h1E : star (1 - E) = 1 - E := by
      rw [star_sub (1 : PathHilbertOp m (2 * N + 2)) E, star_one, he_proj.isSelfAdjoint.star_eq]
    rw [star_mul, h1E, he_proj.isSelfAdjoint.star_eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hEEB]; abel
  rw [hsub]; exact (pathState hm (2 * N + 2)).map_nonneg (star_mul_self_nonneg _)
private noncomputable def biInfRep {m : ℕ} (hm : 3 ≤ m) :
    SP →⋆ₐ[ℂ] (BiInfH hm →L[ℂ] BiInfH hm) :=
  (biInfTrace hm).boundedRepresentation (continuous_leftMul_biInfTrace hm)
private lemma biInfRep_eq_of_eventually_evalStage_eq {m : ℕ} (hm : 3 ≤ m) {p q : SP}
    (hpq : ∃ N : ℕ, ∀ n ≥ N, evalStage m n p = evalStage m n q) :
    biInfRep hm p = biInfRep hm q := by
  obtain ⟨N₀, hN₀⟩ := hpq; refine (biInfTrace hm).hilbertClassMap_clm_ext fun b ↦ ?_
  rw [biInfRep, (biInfTrace hm).boundedRepresentation_hilbertClassMap,
    (biInfTrace hm).boundedRepresentation_hilbertClassMap, ← sub_eq_zero, ← map_sub,
    (biInfTrace hm).hilbertClassMap_eq_zero_iff]
  obtain ⟨Nd, hNd⟩ := exists_evalStage_coherent m (star (p * b - q * b) * (p * b - q * b))
  rw [biInfTrace_eq_at hm (n := max N₀ Nd) (fun k hk ↦ hNd k (by omega)), map_mul,
    show evalStage m (max N₀ Nd) (p * b - q * b) = 0 by
      rw [map_sub, map_mul, map_mul, hN₀ _ (le_max_left _ _), sub_self],
    mul_zero, map_zero, map_zero]
private noncomputable def spShift : SP ≃⋆ₐ[ℂ] SP :=
  StarAlgEquiv.ofStarAlgHom (StarPolynomial.lift fun z : ℤ ↦ StarPolynomial.X (z + 1))
    (StarPolynomial.lift fun z : ℤ ↦ StarPolynomial.X (z - 1))
    (StarPolynomial.hom_ext fun z ↦ by simp) (StarPolynomial.hom_ext fun z ↦ by simp)
private lemma biInfTrace_spShift {m : ℕ} (hm : 3 ≤ m) (p : SP) :
    biInfTrace hm (spShift p) = biInfTrace hm p := by
  obtain ⟨N₃, h₃⟩ := exists_evalStage_hom_eq m spShift.toStarAlgHom
    (fun n ↦ (tlLeftIncl (2 * n + 3)).comp (tlLeftIncl (2 * n + 2))) (fun z ↦
      ⟨z.natAbs, fun n hn ↦ by
        change evalStage m (n + 1) (spShift (StarPolynomial.X z)) =
          tlLeftIncl (2 * n + 3) (tlLeftIncl (2 * n + 2) (evalStage m n (StarPolynomial.X z)))
        rw [show spShift (StarPolynomial.X z) = StarPolynomial.X (z + 1) by simp [spShift],
          evalStage_X_of_le m (by omega), evalStage_X_of_le m hn, map_smul, map_smul,
          tlLeftIncl_e, tlLeftIncl_e]; congr 2; ext; dsimp; omega⟩) p
  obtain ⟨N₁, h₁⟩ := exists_evalStage_coherent m p
  obtain ⟨N₂, h₂⟩ := exists_evalStage_coherent m (spShift p); let N := max N₁ (max N₂ N₃)
  rw [biInfTrace_eq_at hm (n := N + 1) (fun k hk ↦ h₂ k (by omega)),
    biInfTrace_eq_at hm (n := N) (fun k hk ↦ h₁ k (by omega)),
    show evalStage m (N + 1) (spShift p) = _ from h₃ N (by omega)]
  exact (pathState_pathRep_tlLeftIncl hm (2 * N + 3) _).trans
    (pathState_pathRep_tlLeftIncl hm (2 * N + 2) _)
private lemma gns_norm_eq_of_trace {m : ℕ} (hm : 3 ≤ m) {α : SP ≃⋆ₐ[ℂ] SP}
    (hα : ∀ a, biInfTrace hm (α a) = biInfTrace hm a) (a : SP) :
    ‖(biInfTrace hm).hilbertClassMap (α a)‖ = ‖(biInfTrace hm).hilbertClassMap a‖ := by
  have hsq : ‖(biInfTrace hm).hilbertClassMap (α a)‖ ^ 2 =
      ‖(biInfTrace hm).hilbertClassMap a‖ ^ 2 := by
    rw [(biInfTrace hm).norm_hilbertClassMap_sq, (biInfTrace hm).norm_hilbertClassMap_sq,
      ← map_star, ← map_mul, hα]
  nlinarith [norm_nonneg ((biInfTrace hm).hilbertClassMap (α a)),
    norm_nonneg ((biInfTrace hm).hilbertClassMap a)]
private noncomputable def gnsShiftMap {m : ℕ} (hm : 3 ≤ m) (β : SP ≃⋆ₐ[ℂ] SP) :
    BiInfH hm →L[ℂ] BiInfH hm :=
  LinearMap.extendOfNorm
    ((biInfTrace hm).hilbertClassMap.comp β.toAlgEquiv.toLinearEquiv.toLinearMap)
    (biInfTrace hm).hilbertClassMap
private lemma gnsShiftMap_apply {m : ℕ} (hm : 3 ≤ m) {β : SP ≃⋆ₐ[ℂ] SP}
    (hβ : ∀ a, biInfTrace hm (β a) = biInfTrace hm a) (a : SP) :
    gnsShiftMap hm β ((biInfTrace hm).hilbertClassMap a) = (biInfTrace hm).hilbertClassMap (β a) :=
  LinearMap.extendOfNorm_eq (biInfTrace hm).denseRange_hilbertClassMap
    ⟨1, fun b ↦ by rw [one_mul]; exact (gns_norm_eq_of_trace hm hβ b).le⟩ a
private noncomputable def gnsShiftUnitary {m : ℕ} (hm : 3 ≤ m) : BiInfH hm ≃ₗᵢ[ℂ] BiInfH hm :=
  have hα := biInfTrace_spShift hm
  have hαs : ∀ a, biInfTrace hm (spShift.symm a) = biInfTrace hm a := fun a ↦ by
    rw [← hα (spShift.symm a), spShift.apply_symm_apply]
  { toLinearMap := (gnsShiftMap hm spShift).toLinearMap, invFun := gnsShiftMap hm spShift.symm
    left_inv := fun v ↦ DFunLike.congr_fun ((biInfTrace hm).hilbertClassMap_clm_ext
      (f := (gnsShiftMap hm spShift.symm).comp (gnsShiftMap hm spShift))
      (g := ContinuousLinearMap.id ℂ _) fun a ↦ by
        change gnsShiftMap hm spShift.symm (gnsShiftMap hm spShift _) = _
        rw [gnsShiftMap_apply hm hα, gnsShiftMap_apply hm hαs, spShift.symm_apply_apply]; rfl) v
    right_inv := fun v ↦ DFunLike.congr_fun ((biInfTrace hm).hilbertClassMap_clm_ext
      (f := (gnsShiftMap hm spShift).comp (gnsShiftMap hm spShift.symm))
      (g := ContinuousLinearMap.id ℂ _) fun a ↦ by
        change gnsShiftMap hm spShift (gnsShiftMap hm spShift.symm _) = _
        rw [gnsShiftMap_apply hm hαs, gnsShiftMap_apply hm hα, spShift.apply_symm_apply]; rfl) v
    norm_map' := fun v ↦ closure_minimal (by
      rintro _ ⟨a, rfl⟩; change ‖gnsShiftMap hm spShift _‖ = _
      rw [gnsShiftMap_apply hm hα]; exact gns_norm_eq_of_trace hm hα a)
      (isClosed_eq (gnsShiftMap hm spShift).continuous.norm continuous_norm)
      ((biInfTrace hm).denseRange_hilbertClassMap v) }
private lemma gnsShiftUnitary_conj {m : ℕ} (hm : 3 ≤ m) (a : SP) :
    (gnsShiftUnitary hm).conjStarAlgEquiv (biInfRep hm a) = biInfRep hm (spShift a) := by
  have hα := biInfTrace_spShift hm
  have hαs : ∀ x, biInfTrace hm (spShift.symm x) = biInfTrace hm x := fun x ↦ by
    rw [← hα (spShift.symm x), spShift.apply_symm_apply]
  refine (biInfTrace hm).hilbertClassMap_clm_ext fun b ↦ ?_
  change gnsShiftMap hm spShift (biInfRep hm a (gnsShiftMap hm spShift.symm _)) = _
  rw [gnsShiftMap_apply hm hαs, biInfRep, (biInfTrace hm).boundedRepresentation_hilbertClassMap,
    gnsShiftMap_apply hm hα, map_mul, spShift.apply_symm_apply,
    (biInfTrace hm).boundedRepresentation_hilbertClassMap]
private lemma gnsShiftUnitary_symm_conj {m : ℕ} (hm : 3 ≤ m) (a : SP) :
    (gnsShiftUnitary hm).symm.conjStarAlgEquiv (biInfRep hm a) = biInfRep hm (spShift.symm a) := by
  have h := congrArg (gnsShiftUnitary hm).symm.conjStarAlgEquiv
    (gnsShiftUnitary_conj hm (spShift.symm a))
  rw [spShift.apply_symm_apply] at h
  have hinv : (gnsShiftUnitary hm).symm.conjStarAlgEquiv
      ((gnsShiftUnitary hm).conjStarAlgEquiv (biInfRep hm (spShift.symm a))) =
      biInfRep hm (spShift.symm a) := by
    ext v; simp [LinearIsometryEquiv.conjStarAlgEquiv]
  rw [hinv] at h; exact h.symm
private lemma gnsShiftUnitary_apply_Ω {m : ℕ} (hm : 3 ≤ m) :
    gnsShiftUnitary hm (biInfΩ hm) = biInfΩ hm := by
  have hΩ_eq : biInfΩ hm = (biInfTrace hm).hilbertClassMap 1 := by
    have h := (biInfTrace hm).boundedRepresentation_hilbertCyclicVector
      (continuous_leftMul_biInfTrace hm) 1
    simpa [biInfRep] using h
  rw [hΩ_eq]; change gnsShiftMap hm spShift ((biInfTrace hm).hilbertClassMap 1) = _
  rw [gnsShiftMap_apply hm (biInfTrace_spShift hm), map_one]
private lemma inner_conj_gnsShiftUnitary_symm {m : ℕ} (hm : 3 ≤ m)
    (T : BiInfH hm →L[ℂ] BiInfH hm) :
    ⟪biInfΩ hm, (gnsShiftUnitary hm).symm.conjStarAlgEquiv T (biInfΩ hm)⟫_ℂ =
      ⟪biInfΩ hm, T (biInfΩ hm)⟫_ℂ := by
  have hΩ1 : gnsShiftUnitary hm (biInfΩ hm) = biInfΩ hm := gnsShiftUnitary_apply_Ω hm
  have hΩ2 : (gnsShiftUnitary hm).symm (biInfΩ hm) = biInfΩ hm := by
    simpa using (congrArg (gnsShiftUnitary hm).symm hΩ1).symm
  calc ⟪biInfΩ hm, (gnsShiftUnitary hm).symm.conjStarAlgEquiv T (biInfΩ hm)⟫_ℂ
      = ⟪(gnsShiftUnitary hm).symm (biInfΩ hm), (gnsShiftUnitary hm).symm (T (biInfΩ hm))⟫_ℂ := by
        change ⟪biInfΩ hm, (gnsShiftUnitary hm).symm (T (gnsShiftUnitary hm (biInfΩ hm)))⟫_ℂ = _
        rw [hΩ1, hΩ2]
    _ = ⟪biInfΩ hm, T (biInfΩ hm)⟫_ℂ := (gnsShiftUnitary hm).symm.inner_map_map _ _
private lemma biInfRep_X_star {m : ℕ} (hm : 3 ≤ m) (z : ℤ) :
    star (biInfRep hm (spX z)) = biInfRep hm (spX z) := by
  rw [← map_star]; refine biInfRep_eq_of_eventually_evalStage_eq hm ⟨z.natAbs, fun n hn ↦ ?_⟩
  rw [map_star, evalStage_X_of_le m hn, star_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, star_e]
private lemma biInfRep_X_adj {m : ℕ} (hm : 3 ≤ m) {z w : ℤ} (h : z + 1 = w ∨ w + 1 = z) :
    biInfRep hm (spX z) * biInfRep hm (spX w) * biInfRep hm (spX z) =
      ((pathIndexParam m)⁻¹ : ℝ) • biInfRep hm (spX z) := by
  have hδsq : (pL m : ℂ) * (pL m : ℂ) = (pathIndexParam m : ℂ) := by
    norm_cast; rw [← sq, pathLoopParam_sq]
  rw [← Complex.coe_smul, Complex.ofReal_inv, ← map_mul, ← map_mul, ← map_smul]
  refine biInfRep_eq_of_eventually_evalStage_eq hm ⟨max z.natAbs w.natAbs, fun n hn ↦ ?_⟩
  rw [map_mul, map_mul, map_smul, evalStage_X_of_le m (by omega), evalStage_X_of_le m (by omega),
    smul_mul_smul_comm, smul_mul_smul_comm, e_mul_e_mul_e (by dsimp only; omega), smul_smul,
    ← hδsq, mul_inv]
private lemma biInfRep_X_comm {m : ℕ} (hm : 3 ≤ m) {z w : ℤ} (h : z + 2 ≤ w ∨ w + 2 ≤ z) :
    biInfRep hm (spX z) * biInfRep hm (spX w) = biInfRep hm (spX w) * biInfRep hm (spX z) := by
  rw [← map_mul, ← map_mul]
  refine biInfRep_eq_of_eventually_evalStage_eq hm ⟨max z.natAbs w.natAbs, fun n hn ↦ ?_⟩
  rw [map_mul, map_mul, evalStage_X_of_le m (by omega), evalStage_X_of_le m (by omega),
    smul_mul_smul_comm, smul_mul_smul_comm, (commute_e (by dsimp only; omega)).eq]
private lemma biInfRep_X_proj {m : ℕ} (hm : 3 ≤ m) (z : ℤ) :
    IsStarProjection (biInfRep hm (spX z)) := by
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  refine ⟨?_, biInfRep_X_star hm z⟩; change biInfRep hm (spX z) * biInfRep hm (spX z) = _
  rw [← map_mul]; refine biInfRep_eq_of_eventually_evalStage_eq hm ⟨z.natAbs, fun n hn ↦ ?_⟩
  rw [map_mul, evalStage_X_of_le m hn, smul_mul_smul_comm, e_mul_self, smul_smul, mul_assoc,
    inv_mul_cancel₀ hδ, mul_one]
private noncomputable def discreteTowerRaw {m : ℕ} (hm : 3 ≤ m) :
    JonesSubfactorTower (BiInfH hm) (pathIndexParam m) where
  one_le_index := one_le_of_mem_jonesIndexValues (Or.inl ⟨m, hm, rfl⟩)
  alg k := adjoin {T | ∃ z : ℤ, -(k : ℤ) ≤ z ∧ T = biInfRep hm (spX z)}
  alg_mono _ _ hjk := adjoin_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, by omega, rfl⟩)
  proj i := biInfRep hm (spX (-(i : ℤ) - 2))
  isStarProjection_proj i := biInfRep_X_proj hm _
  proj_mem_alg i := subset_adjoin _ ⟨-(i : ℤ) - 2, by omega, rfl⟩
  proj_mem_commutant i := by
    rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]
    rintro y (⟨z, hz, rfl⟩ | hy)
    · exact biInfRep_X_comm hm (Or.inr (by omega))
    · rw [Set.mem_star] at hy; obtain ⟨z, hz, hzy⟩ := hy
      rw [show y = biInfRep hm (spX z) by rw [← star_star y, hzy, biInfRep_X_star hm z]]
      exact biInfRep_X_comm hm (Or.inr (by omega))
  proj_comm_of_add_two_le {i j} hij := biInfRep_X_comm hm (Or.inr (by omega))
  proj_mul_succ_mul i := biInfRep_X_adj hm (Or.inr (by omega))
  succ_mul_proj_mul i := biInfRep_X_adj hm (Or.inl (by omega))
private noncomputable def oneSidedAlg {m : ℕ} (hm : 3 ≤ m) : VonNeumannAlgebra (BiInfH hm) :=
  adjoin {T | ∃ n : ℕ, T = biInfRep hm (spX (n : ℤ))}
private lemma discreteTowerRaw_alg_zero_eq_oneSided {m : ℕ} (hm : 3 ≤ m) :
    (discreteTowerRaw hm).alg 0 = oneSidedAlg hm := by
  change adjoin _ = adjoin _; congr 1; ext T
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z.toNat, h ▸ congrArg _ (congrArg _ (Int.toNat_of_nonneg (by
    simpa using hz)).symm)⟩, fun ⟨n, h⟩ ↦ ⟨(n : ℤ), by simp, h⟩⟩
private lemma discreteTowerRaw_alg_eq_map_succ {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (discreteTowerRaw hm).alg k =
      ((discreteTowerRaw hm).alg (k + 1)).mapLinearIsometryEquiv (gnsShiftUnitary hm) := by
  change adjoin _ = (adjoin _).mapLinearIsometryEquiv _
  rw [mapLinearIsometryEquiv_adjoin]; congr 1; ext T; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨biInfRep hm (spX (z - 1)), ⟨z - 1, by omega, rfl⟩, by
      rw [gnsShiftUnitary_conj, show spShift (spX (z - 1)) = spX z by simp [spShift]]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [gnsShiftUnitary_conj, show spShift (spX z) = spX (z + 1) by simp [spShift]]
    exact ⟨z + 1, by omega, rfl⟩
/-! ### Section 5: AFD, Factoriality, Type `II_1`, Subfactor Index, and Discrete Realization -/
private noncomputable def biInfTotalAlg {m : ℕ} (hm : 3 ≤ m) : VonNeumannAlgebra (BiInfH hm) :=
  adjoin (Set.range (biInfRep hm))
private lemma discreteTowerRaw_alg_le_biInfTotalAlg {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (discreteTowerRaw hm).alg k ≤ biInfTotalAlg hm :=
  adjoin_le_iff.mpr (by rintro _ ⟨z, _, rfl⟩; exact subset_adjoin _ ⟨spX z, rfl⟩)
private lemma biInfRep_inner_cyclic {m : ℕ} (hm : 3 ≤ m) (a : SP) :
    ⟪biInfΩ hm, biInfRep hm a (biInfΩ hm)⟫_ℂ = biInfTrace hm a := by
  rw [← (biInfTrace hm).hilbertPositiveLinearMap_apply]
  exact (biInfTrace hm).hilbertPositiveLinearMap_boundedRepresentation
    (continuous_leftMul_biInfTrace hm) a
private lemma biInfTrace_spX {m : ℕ} (hm : 3 ≤ m) (z : ℤ) :
    biInfTrace hm (spX z) = (pathIndexParam m : ℂ)⁻¹ := by
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  have hcoh : ∀ k ≥ z.natAbs,
      evalStage m (k + 1) (spX z) = tlShiftIncl (2 * k + 2) (evalStage m k (spX z)) :=
    fun k hk ↦ by
      rw [evalStage_X_of_le m (by omega), evalStage_X_of_le m hk, map_smul, tlShiftIncl_e]
      congr 2; ext; dsimp; omega
  rw [biInfTrace_eq_at hm hcoh, evalStage_X_of_le m le_rfl]
  have he : e (pL m : ℂ) ⟨(z + z.natAbs).toNat, by omega⟩ =
      tlEmbed 2 (z + z.natAbs).toNat (2 * z.natAbs + 2) (by omega)
        (e (pL m : ℂ) ⟨0, by omega⟩) := by
    rw [tlEmbed_e]; congr 1; ext; dsimp; omega
  rw [he, map_smul, map_smul, pathState_pathRep_tlEmbed hm, pathRep_e_coxeter_path_algebra,
    map_smul, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have h1 := pathState_pathRep_strandIncl_mul_pathProj hm 0 1
  rw [map_one, map_one, one_mul, map_one, pathState_one, mul_one] at h1
  exact h1
private lemma biInfRep_spX_ne_zero {m : ℕ} (hm : 3 ≤ m) (z : ℤ) :
    biInfRep hm (spX z) ≠ 0 := fun h0 ↦ by
  have h := biInfRep_inner_cyclic hm (spX z)
  rw [h0, zero_apply, inner_zero_right, biInfTrace_spX hm z] at h
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (pathIndexParam_pos hm).ne') h.symm
private lemma star_union_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (S : Set (H →L[ℂ] H)) ∪ star (S : Set (H →L[ℂ] H)) = (S : Set (H →L[ℂ] H)) := by
  ext x; exact ⟨fun h ↦ h.elim id fun hx ↦ (star_star x) ▸ star_mem hx, Or.inl⟩
private lemma mem_biInfTotalAlg_iff_strong_approx {m : ℕ} (hm : 3 ≤ m)
    (T : BiInfH hm →L[ℂ] BiInfH hm) :
    T ∈ biInfTotalAlg hm ↔ ∀ (k : ℕ) (v : Fin k → BiInfH hm) {ε : ℝ}, 0 < ε →
      ∃ s : BiInfH hm →L[ℂ] BiInfH hm,
        s ∈ (biInfRep hm).range ∧ ∀ i, ‖T (v i) - s (v i)‖ < ε := by
  rw [← SetLike.mem_coe, biInfTotalAlg, coe_adjoin,
    show Set.range (biInfRep hm) = SetLike.coe (biInfRep hm).range from rfl,
    star_union_eq_self]
  exact mem_bicommutant_iff_strong_approx (biInfRep hm).range T
private lemma isTracialCyclicVector_biInfTotalAlg {m : ℕ} (hm : 3 ≤ m) :
    (biInfTotalAlg hm).IsTracialCyclicVector (biInfΩ hm) := by
  set Ω := biInfΩ hm
  have htr_approx : ∀ (u₁ u₂ v₁ v₂ : BiInfH hm) (T : BiInfH hm →L[ℂ] BiInfH hm),
      T ∈ biInfTotalAlg hm →
      (∀ s : BiInfH hm →L[ℂ] BiInfH hm,
        s ∈ (biInfRep hm).range → ⟪u₁, s v₁⟫_ℂ = ⟪u₂, s v₂⟫_ℂ) →
      ⟪u₁, T v₁⟫_ℂ = ⟪u₂, T v₂⟫_ℂ := fun u₁ u₂ v₁ v₂ T hT hS ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_; set C := max ‖u₁‖ (max ‖u₂‖ 1)
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨s, hs, ha⟩ := (mem_biInfTotalAlg_iff_strong_approx hm T).mp hT 2 ![v₁, v₂]
      (div_pos hε (by positivity : 0 < 2 * C))
    have h1 : ‖T v₁ - s v₁‖ < ε / (2 * C) := by simpa using ha 0
    have h2 : ‖T v₂ - s v₂‖ < ε / (2 * C) := by simpa using ha 1
    rw [dist_eq_norm, show ⟪u₁, T v₁⟫_ℂ - ⟪u₂, T v₂⟫_ℂ =
      ⟪u₁, T v₁ - s v₁⟫_ℂ + ⟪u₂, s v₂ - T v₂⟫_ℂ by
        rw [inner_sub_right, inner_sub_right, hS s hs]; ring]
    calc ‖⟪u₁, T v₁ - s v₁⟫_ℂ + ⟪u₂, s v₂ - T v₂⟫_ℂ‖
        ≤ ‖u₁‖ * ‖T v₁ - s v₁‖ + ‖u₂‖ * ‖s v₂ - T v₂‖ :=
          le_trans (norm_add_le _ _)
            (add_le_add (norm_inner_le_norm (𝕜 := ℂ) u₁ (T v₁ - s v₁))
              (norm_inner_le_norm (𝕜 := ℂ) u₂ (s v₂ - T v₂)))
      _ ≤ C * (ε / (2 * C)) + C * (ε / (2 * C)) := by
          rw [norm_sub_rev (s v₂) (T v₂)]
          exact add_le_add (mul_le_mul (le_max_left _ _) h1.le (norm_nonneg _) hC.le)
            (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) h2.le (norm_nonneg _) hC.le)
      _ = ε := by field_simp; ring
  have hMS : ∀ x ∈ biInfTotalAlg hm, ∀ s : BiInfH hm →L[ℂ] BiInfH hm,
      s ∈ (biInfRep hm).range → ⟪Ω, (x * s) Ω⟫_ℂ = ⟪Ω, (s * x) Ω⟫_ℂ := fun x hx s hs ↦ by
    change ⟪Ω, x (s Ω)⟫_ℂ = ⟪Ω, s (x Ω)⟫_ℂ
    conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_left]
    refine htr_approx Ω (star s Ω) (s Ω) Ω x hx fun t ht ↦ ?_
    obtain ⟨a, rfl⟩ := hs; obtain ⟨b, rfl⟩ := ht
    change ⟪Ω, biInfRep hm b (biInfRep hm a Ω)⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (biInfRep hm a) Ω, biInfRep hm b Ω⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪Ω, (biInfRep hm b * biInfRep hm a) Ω⟫_ℂ = ⟪Ω, (biInfRep hm a * biInfRep hm b) Ω⟫_ℂ
    rw [← map_mul, ← map_mul, biInfRep_inner_cyclic, biInfRep_inner_cyclic, biInfTrace_mul_comm]
  refine ⟨(biInfTrace hm).norm_hilbertCyclicVector (biInfTrace_one hm), ?_, fun x y ↦ ?_⟩
  · rw [isCyclicVector_iff, eq_top_iff]; intro v _
    exact closure_mono (by
      rintro _ ⟨a, rfl⟩; exact ⟨biInfRep hm a, subset_adjoin _ ⟨a, rfl⟩,
        (biInfTrace hm).boundedRepresentation_hilbertCyclicVector _ a⟩)
      ((biInfTrace hm).denseRange_hilbertClassMap v)
  · change ⟪Ω, x.1 (y.1 Ω)⟫_ℂ = ⟪Ω, y.1 (x.1 Ω)⟫_ℂ; rw [← ContinuousLinearMap.adjoint_inner_left]
    refine htr_approx (star x.1 Ω) Ω Ω (x.1 Ω) y.1 y.2 fun s hs ↦ ?_
    change ⟪ContinuousLinearMap.adjoint x.1 Ω, s Ω⟫_ℂ = ⟪Ω, s (x.1 Ω)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]; exact hMS x.1 x.2 s hs
private lemma isTLJProjectionFamily_oneSided {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    IsTLJProjectionFamily (pathIndexParam m) (fun i : Fin (n - 1) ↦ biInfRep hm (spX (i.1 : ℤ))) :=
  ⟨pathIndexParam_pos hm, fun _ ↦ biInfRep_X_proj hm _, fun _ _ hij ↦ biInfRep_X_comm hm (by omega),
    fun _ _ hij ↦ by
      change biInfRep hm (spX _) * biInfRep hm (spX _) * biInfRep hm (spX _) = _
      rw [← Complex.ofReal_inv, Complex.coe_smul]; exact biInfRep_X_adj hm (by omega)⟩
private noncomputable def oneSidedTLHom {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    TLm m n →⋆ₐ[ℂ] (BiInfH hm →L[ℂ] BiInfH hm) :=
  (isTLJProjectionFamily_oneSided hm n).liftStarAlgHomOfSq (pathLoopParam_sq m)
private lemma oneSidedTLHom_e {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (i : Fin (n - 1)) :
    oneSidedTLHom hm n (e (pL m : ℂ) i) = (pL m : ℂ) • biInfRep hm (spX (i.1 : ℤ)) :=
  (isTLJProjectionFamily_oneSided hm n).liftStarAlgHomOfSq_e _ i
private lemma oneSidedTLHom_strandIncl {m : ℕ} (hm : 3 ≤ m) {n : ℕ} (x : TLm m (n + 1)) :
    oneSidedTLHom hm (n + 2) (strandIncl x) = oneSidedTLHom hm (n + 1) x :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext
    (F := (oneSidedTLHom hm (n + 2)).toAlgHom.comp strandIncl)
    (G := (oneSidedTLHom hm (n + 1)).toAlgHom) fun i ↦ by
      change oneSidedTLHom hm (n + 2) (strandIncl (e _ i)) = oneSidedTLHom hm (n + 1) (e _ i)
      rw [strandIncl_e, oneSidedTLHom_e, oneSidedTLHom_e]; rfl) x
private lemma oneSidedTLHom_mem_oneSidedAlg {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    oneSidedTLHom hm n x ∈ oneSidedAlg hm := by
  induction x using TemperleyLieb.induction with
  | e i => rw [oneSidedTLHom_e]; exact SMulMemClass.smul_mem _ (subset_adjoin _ ⟨i.1, rfl⟩)
  | algebraMap c => rw [AlgHomClass.commutes]; exact algebraMap_mem _ c
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
private lemma oneSidedAlg_le_biInfTotalAlg {m : ℕ} (hm : 3 ≤ m) :
    oneSidedAlg hm ≤ biInfTotalAlg hm :=
  adjoin_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact subset_adjoin _ ⟨spX (n : ℤ), rfl⟩)
private lemma inner_oneSidedTLHom {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    ⟪biInfΩ hm, oneSidedTLHom hm n x (biInfΩ hm)⟫_ℂ =
      pathState hm n (pathRepCoxeterPathAlgebra hm n x) := by
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  obtain ⟨p, hp_eq, hp_ev⟩ : ∃ p : SP, oneSidedTLHom hm n x = biInfRep hm p ∧
      ∀ j (hj : n ≤ j), evalStage m j p = tlEmbed n j (2 * j + 2) (by omega) x := by
    induction x using TemperleyLieb.induction with
    | e i =>
      refine ⟨(pL m : ℂ) • spX (i.1 : ℤ), by rw [oneSidedTLHom_e, map_smul], fun j hj ↦ ?_⟩
      rw [map_smul, evalStage_X_of_le m (by simp only [Int.natAbs_natCast]; omega), smul_smul,
        mul_inv_cancel₀ hδ, one_smul, tlEmbed_e]; congr 1
    | algebraMap c => exact ⟨algebraMap ℂ _ c, by simp only [AlgHomClass.commutes],
        fun _ _ ↦ by simp only [AlgHomClass.commutes]⟩
    | add _ _ ha hb => obtain ⟨p₁, h1, he1⟩ := ha; obtain ⟨p₂, h2, he2⟩ := hb; exact ⟨p₁ + p₂,
        by simp [h1, h2], fun j hj ↦ by simp [he1 j hj, he2 j hj]⟩
    | mul _ _ ha hb => obtain ⟨p₁, h1, he1⟩ := ha; obtain ⟨p₂, h2, he2⟩ := hb; exact ⟨p₁ * p₂,
        by simp [h1, h2], fun j hj ↦ by simp [he1 j hj, he2 j hj]⟩
  have hp_coh : ∀ j ≥ n, evalStage m (j + 1) p = tlShiftIncl (2 * j + 2) (evalStage m j p) :=
    fun j hj ↦ by
      rw [hp_ev (j + 1) (by omega), hp_ev j hj]
      exact DFunLike.congr_fun (TemperleyLieb.hom_ext
        (F := (tlEmbed n (j + 1) (2 * (j + 1) + 2) (by omega)).toAlgHom)
        (G := (tlShiftIncl (2 * j + 2)).toAlgHom.comp (tlEmbed n j (2 * j + 2) (by omega)).toAlgHom)
        fun i ↦ by
          change tlEmbed n (j + 1) _ _ (e _ i) = tlShiftIncl _ (tlEmbed n j _ _ (e _ i))
          rw [tlEmbed_e, tlEmbed_e, tlShiftIncl_e]; congr 1) x
  rw [hp_eq, biInfRep_inner_cyclic, biInfTrace_eq_at hm hp_coh, hp_ev n le_rfl,
    pathState_pathRep_tlEmbed hm]
private lemma oneSidedTLHom_eq_zero_iff {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    oneSidedTLHom hm n x = 0 ↔ pathMatrixRep hm n x = 0 := by
  have hsq_eq : ((‖oneSidedTLHom hm n x (biInfΩ hm)‖ : ℂ) ^ 2) =
      pathState hm n
        (star (pathRepCoxeterPathAlgebra hm n x) * pathRepCoxeterPathAlgebra hm n x) := by
    rw [show ((‖oneSidedTLHom hm n x (biInfΩ hm)‖ : ℂ) ^ 2) =
          ⟪oneSidedTLHom hm n x (biInfΩ hm), oneSidedTLHom hm n x (biInfΩ hm)⟫_ℂ from
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (oneSidedTLHom hm n x (biInfΩ hm))).symm,
      ← ContinuousLinearMap.adjoint_inner_right]
    change ⟪biInfΩ hm, (star (oneSidedTLHom hm n x) * oneSidedTLHom hm n x) (biInfΩ hm)⟫_ℂ = _
    rw [← map_star, ← map_mul, inner_oneSidedTLHom, map_mul, map_star]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hx, zero_apply, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero] at hsq_eq
    have hrep := (isFaithful_pathState hm n) _ hsq_eq.symm
    rw [pathRep_eq_toEuclideanCLM] at hrep
    exact Matrix.toEuclideanCLM.injective (by simpa using hrep)
  · rw [pathRep_eq_toEuclideanCLM, hx, map_zero, mul_zero, map_zero] at hsq_eq
    exact (isTracialCyclicVector_biInfTotalAlg hm).isSeparatingVector
      (oneSidedAlg_le_biInfTotalAlg hm (oneSidedTLHom_mem_oneSidedAlg hm n x))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast hsq_eq)))
private noncomputable def stageVNA {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : VonNeumannAlgebra (BiInfH hm) :=
  adjoin (SetLike.coe (oneSidedTLHom hm n).range)
private lemma stageVNA_le_oneSidedAlg {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    stageVNA hm n ≤ oneSidedAlg hm :=
  adjoin_le_iff.mpr (by rintro _ ⟨x, rfl⟩; exact oneSidedTLHom_mem_oneSidedAlg hm n x)
private lemma stageVNA_mono {m : ℕ} (hm : 3 ≤ m) : Monotone (stageVNA hm) :=
  monotone_nat_of_le_succ fun n ↦ adjoin_mono <| by cases n with
    | zero => rintro (T : BiInfH hm →L[ℂ] BiInfH hm) ⟨x, rfl⟩
              induction x using TemperleyLieb.induction with
      | e i => exact Fin.elim0 i
      | algebraMap c => exact ⟨algebraMap ℂ _ c, by simp⟩
      | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    | succ k =>
      rintro (T : BiInfH hm →L[ℂ] BiInfH hm) ⟨x, rfl⟩
      exact ⟨strandIncl x, oneSidedTLHom_strandIncl hm x⟩
private lemma finiteDimensional_oneSidedTLHom_range {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    FiniteDimensional ℂ
      ((oneSidedTLHom hm n).range : StarSubalgebra ℂ (BiInfH hm →L[ℂ] BiInfH hm)) := by
  have hker : LinearMap.ker (oneSidedTLHom hm n).toLinearMap =
      LinearMap.ker (pathMatrixRep hm n).toLinearMap :=
    Submodule.ext fun x ↦ oneSidedTLHom_eq_zero_iff hm n x
  let R : StarSubalgebra ℂ (BiInfH hm →L[ℂ] BiInfH hm) := (oneSidedTLHom hm n).range
  let f : R →ₗ[ℂ] LinearMap.range (oneSidedTLHom hm n).toLinearMap :=
    { toFun := fun T ↦ ⟨T.1, T.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((LinearEquiv.ofBijective f
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : LinearMap.range _ → _) h),
      fun T ↦ ⟨⟨T.1, T.2⟩, rfl⟩⟩).trans <|
    (oneSidedTLHom hm n).toLinearMap.quotKerEquivRange.symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker).trans
        (pathMatrixRep hm n).toLinearMap.quotKerEquivRange).symm.finiteDimensional
private lemma mem_stageVNA_iff {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (T : BiInfH hm →L[ℂ] BiInfH hm) :
    T ∈ stageVNA hm n ↔ T ∈ (oneSidedTLHom hm n).range := by
  have := finiteDimensional_oneSidedTLHom_range hm n
  refine ⟨fun hT ↦ ?_, fun hT ↦ subset_adjoin _ hT⟩
  have hT_bi : T ∈ (SetLike.coe (oneSidedTLHom hm n).range).centralizer.centralizer := by
    rw [← SetLike.mem_coe, stageVNA, coe_adjoin, star_union_eq_self] at hT; exact hT
  set Ω := biInfΩ hm
  let R : StarSubalgebra ℂ (BiInfH hm →L[ℂ] BiInfH hm) := (oneSidedTLHom hm n).range
  let ev : R →ₗ[ℂ] BiInfH hm :=
    { toFun := fun s ↦ (s : BiInfH hm →L[ℂ] BiInfH hm) Ω
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem_cl : T Ω ∈ (LinearMap.range ev : Set (BiInfH hm)) := by
    rw [← (Submodule.isClosed_of_finiteDimensional (LinearMap.range ev)).closure_eq,
      Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs, happrox⟩ := (mem_bicommutant_iff_strong_approx _ T).mp hT_bi 1 ![Ω] hε
    exact ⟨s Ω, ⟨⟨s, hs⟩, rfl⟩, by simpa [dist_eq_norm] using happrox 0⟩
  obtain ⟨⟨s, hs⟩, hs_eq⟩ := hmem_cl; change s Ω = T Ω at hs_eq
  exact (sub_eq_zero.mp ((isTracialCyclicVector_biInfTotalAlg hm).isSeparatingVector
    (sub_mem (oneSidedAlg_le_biInfTotalAlg hm (stageVNA_le_oneSidedAlg hm n hT))
      (oneSidedAlg_le_biInfTotalAlg hm (stageVNA_le_oneSidedAlg hm n (subset_adjoin _ hs))))
    (by change T Ω - s Ω = 0; exact sub_eq_zero.mpr hs_eq.symm))) ▸ hs
private lemma isAFD_oneSidedAlg {m : ℕ} (hm : 3 ≤ m) : (oneSidedAlg hm).IsAFD := by
  refine ⟨fun n ↦ (oneSidedTLHom hm n).range, monotone_nat_of_le_succ fun n T hT ↦
      (mem_stageVNA_iff hm (n + 1) T).mp (stageVNA_mono hm (Nat.le_succ n)
        ((mem_stageVNA_iff hm n T).mpr hT)), finiteDimensional_oneSidedTLHom_range hm, le_antisymm
      (adjoin_le_iff.mpr
        (Set.iUnion_subset fun n _ ⟨x, hx⟩ ↦ hx ▸ oneSidedTLHom_mem_oneSidedAlg hm n x)) ?_⟩
  have hδ : (pathLoopParam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  refine adjoin_le_iff.mpr ?_; rintro _ ⟨k, rfl⟩
  refine subset_adjoin _ (Set.mem_iUnion.mpr ⟨k + 2,
    (pathLoopParam m : ℂ)⁻¹ • e (pathLoopParam m : ℂ) (Fin.last k), by
      change oneSidedTLHom hm (k + 2) _ = _
      rw [map_smul, oneSidedTLHom_e, Fin.val_last, smul_smul, inv_mul_cancel₀ hδ, one_smul]⟩)
private lemma pathState_toEuclideanCLM {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (M : Matrix (CP m n) (CP m n) ℂ) : pathState hm n (Matrix.toEuclideanCLM (𝕜 := ℂ) M) =
      ∑ γ : CP m n, (pathConfigWeight m n γ : ℂ) * M γ γ := by
  rw [pathState_apply]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.ofLp_toEuclideanCLM]
  congr 1; simp [Matrix.mulVec, dotProduct]
private lemma stageVNA_le_biInfTotalAlg {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    stageVNA hm n ≤ biInfTotalAlg hm :=
  le_trans (stageVNA_le_oneSidedAlg hm n) (oneSidedAlg_le_biInfTotalAlg hm)
private lemma condExp_center_diag {m : ℕ} (hm : 3 ≤ m) {z : BiInfH hm →L[ℂ] BiInfH hm}
    (hz : z ∈ oneSidedAlg hm ∧ z ∈ (oneSidedAlg hm).commutant) (n : ℕ) {x : TLm m n}
    (hx : oneSidedTLHom hm n x = (tracialCondExp (isTracialCyclicVector_biInfTotalAlg hm)
      (stageVNA_le_biInfTotalAlg hm n) ⟨z, oneSidedAlg_le_biInfTotalAlg hm hz.1⟩).1) :
    (∀ γ₁ γ₂ : CP m n, γ₁ ≠ γ₂ → pathMatrixRep hm n x γ₁ γ₂ = 0) ∧
    (∀ γ₁ γ₂ : CP m n, γ₁.1 (Fin.last n) = γ₂.1 (Fin.last n) →
      pathMatrixRep hm n x γ₁ γ₁ = pathMatrixRep hm n x γ₂ γ₂) :=
  exists_endpoint_scalar_of_comm_pathMatrixRep hm n ⟨x, rfl⟩ fun M ⟨y, hy⟩ ↦ by
    change pathMatrixRep hm n y = M at hy; subst hy
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, ← oneSidedTLHom_eq_zero_iff hm n,
      map_sub, map_mul, map_mul, hx, sub_eq_zero]
    let a : stageVNA hm n := ⟨oneSidedTLHom hm n y, subset_adjoin _ ⟨y, rfl⟩⟩
    have hΩ := isTracialCyclicVector_biInfTotalAlg hm
    have hz_tot := oneSidedAlg_le_biInfTotalAlg hm hz.1
    have h1 := congrArg Subtype.val
      (tracialCondExp_mul_right hΩ (stageVNA_le_biInfTotalAlg hm n) ⟨z, hz_tot⟩ a)
    have h2 := congrArg Subtype.val
      (tracialCondExp_mul_left hΩ (stageVNA_le_biInfTotalAlg hm n) a ⟨z, hz_tot⟩)
    rw [show (⟨z, hz_tot⟩ : biInfTotalAlg hm) * inclusion (stageVNA_le_biInfTotalAlg hm n) a =
        inclusion (stageVNA_le_biInfTotalAlg hm n) a * ⟨z, hz_tot⟩ from
      Subtype.ext (mem_commutant_iff.mp hz.2 a.1 (stageVNA_le_oneSidedAlg hm n a.2)).symm] at h1
    exact h1.symm.trans h2
private lemma condExp_center_bound {m : ℕ} (hm : 3 ≤ m) {z : BiInfH hm →L[ℂ] BiInfH hm}
    (hz : z ∈ oneSidedAlg hm ∧ z ∈ (oneSidedAlg hm).commutant) (n : ℕ) {x : TLm m n}
    (hx : oneSidedTLHom hm n x = (tracialCondExp (isTracialCyclicVector_biInfTotalAlg hm)
      (stageVNA_le_biInfTotalAlg hm n) ⟨z, oneSidedAlg_le_biInfTotalAlg hm hz.1⟩).1) (γ : CP m n) :
    ‖pathMatrixRep hm n x γ γ‖ ≤ ‖z‖ := by
  have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  have hdiag := (condExp_center_diag hm hz n hx).1
  obtain ⟨pγ, hpγ⟩ := single_mem_range_pathMatrixRep hm n γ γ rfl
  change pathMatrixRep hm n pγ = Matrix.single γ γ 1 at hpγ
  have hmul_mat : pathMatrixRep hm n (x * pγ) =
      pathMatrixRep hm n x γ γ • pathMatrixRep hm n pγ := by
    rw [map_mul, hpγ]; ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_ite, smul_zero,
      mul_ite, mul_one, mul_zero]
    by_cases hb : γ = b
    · subst hb; rw [Finset.sum_eq_single γ (fun _ _ hξ ↦ by simp [hξ.symm]) (by simp)]
      by_cases ha : γ = a; · subst ha; simp
      · simp only [ha, and_self, ↓reduceIte]; exact hdiag a γ (Ne.symm ha)
    · simp [hb]
  have hmul_op : oneSidedTLHom hm n x * oneSidedTLHom hm n pγ =
      pathMatrixRep hm n x γ γ • oneSidedTLHom hm n pγ := by
    rw [← map_mul, ← sub_eq_zero, ← map_smul, ← map_sub, oneSidedTLHom_eq_zero_iff hm n,
      map_sub, map_smul, hmul_mat, sub_self]
  have hp_ne : oneSidedTLHom hm n pγ (biInfΩ hm) ≠ 0 := fun h0 ↦ by
    have h1 := (oneSidedTLHom_eq_zero_iff hm n pγ).mp (hΩ.isSeparatingVector
      (oneSidedAlg_le_biInfTotalAlg hm (oneSidedTLHom_mem_oneSidedAlg hm n pγ)) h0)
    rw [hpγ] at h1; have := congrArg (fun M ↦ M γ γ) h1; simp at this
  have h1 : ‖pathMatrixRep hm n x γ γ‖ * ‖oneSidedTLHom hm n pγ (biInfΩ hm)‖ ≤
      ‖oneSidedTLHom hm n x‖ * ‖oneSidedTLHom hm n pγ (biInfΩ hm)‖ := by
    rw [← norm_smul, ← smul_apply, ← hmul_op]; exact (oneSidedTLHom hm n x).le_opNorm _
  exact le_trans (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hp_ne))
    (hx ▸ norm_tracialCondExp_le hΩ (stageVNA_le_biInfTotalAlg hm n)
      ⟨z, oneSidedAlg_le_biInfTotalAlg hm hz.1⟩)
private lemma condExp_center_harmonic {m : ℕ} (hm : 3 ≤ m) {z : BiInfH hm →L[ℂ] BiInfH hm}
    (hz : z ∈ oneSidedAlg hm ∧ z ∈ (oneSidedAlg hm).commutant) (xn : ∀ n, TLm m n)
    (hxn : ∀ n, oneSidedTLHom hm n (xn n) = (tracialCondExp (isTracialCyclicVector_biInfTotalAlg hm)
      (stageVNA_le_biInfTotalAlg hm n) ⟨z, oneSidedAlg_le_biInfTotalAlg hm hz.1⟩).1)
    (c : ℕ → Fin (m - 1) → ℂ) (hc : ∀ n (γ : CP m n), pathMatrixRep hm n (xn n) γ γ =
      c n (γ.1 (Fin.last n))) {k : ℕ} {r : Fin (m - 1)} (hr_le : (r : ℕ) ≤ k + 1)
    (hpar : (r : ℕ) % 2 = (k + 1) % 2) :
    c (k + 1) r = ((pL m * pW m r : ℝ) : ℂ)⁻¹ *
      ∑ s : Fin (m - 1) with IsPathAdj r s, (pW m s : ℂ) * c (k + 2) s := by
  set Ω := biInfΩ hm; have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  have hz_tot := oneSidedAlg_le_biInfTotalAlg hm hz.1
  obtain ⟨γ, hγ⟩ := exists_coxeterPath_last hm hr_le hpar
  obtain ⟨pγ, hpγ⟩ := single_mem_range_pathMatrixRep hm (k + 1) γ γ rfl
  change pathMatrixRep hm (k + 1) pγ = Matrix.single γ γ 1 at hpγ
  let Pγ1 : stageVNA hm (k + 1) := ⟨oneSidedTLHom hm (k + 1) pγ, subset_adjoin _ ⟨pγ, rfl⟩⟩
  let Pγ2 : stageVNA hm (k + 2) := ⟨Pγ1.1, stageVNA_mono hm (Nat.le_succ _) Pγ1.2⟩
  have htr_eq : ⟪Ω, (oneSidedTLHom hm (k + 1) (xn (k + 1)) * Pγ1.1) Ω⟫_ℂ =
      ⟪Ω, (oneSidedTLHom hm (k + 2) (xn (k + 2)) * Pγ2.1) Ω⟫_ℂ := by
    have h1 := vectorTrace_tracialCondExp hΩ (stageVNA_le_biInfTotalAlg hm (k + 1))
      (⟨z, hz_tot⟩ * inclusion (stageVNA_le_biInfTotalAlg hm (k + 1)) Pγ1)
    have h2 := vectorTrace_tracialCondExp hΩ (stageVNA_le_biInfTotalAlg hm (k + 2))
      (⟨z, hz_tot⟩ * inclusion (stageVNA_le_biInfTotalAlg hm (k + 2)) Pγ2)
    rw [tracialCondExp_mul_right] at h1 h2; simp only [vectorTrace_apply] at h1 h2
    rw [hxn (k + 1), hxn (k + 2)]; exact h1.trans h2.symm
  have hLHS : ⟪Ω, (oneSidedTLHom hm (k + 1) (xn (k + 1)) * Pγ1.1) Ω⟫_ℂ =
      (pathConfigWeight m (k + 1) γ : ℂ) * c (k + 1) r := by
    change ⟪Ω, (oneSidedTLHom hm (k + 1) (xn (k + 1)) * oneSidedTLHom hm (k + 1) pγ) Ω⟫_ℂ = _
    rw [← map_mul, inner_oneSidedTLHom, pathRep_eq_toEuclideanCLM, pathState_toEuclideanCLM,
      map_mul, hpγ, Finset.sum_eq_single γ (fun _ _ hξ ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun _ _ ↦ by simp [hξ.symm], mul_zero]) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single γ (fun _ _ hξ ↦ by simp [hξ.symm]) (by simp)]
    simp only [Matrix.single_apply, and_self, ite_true, mul_one, hc, hγ]
  have hRHS : ⟪Ω, (oneSidedTLHom hm (k + 2) (xn (k + 2)) * Pγ2.1) Ω⟫_ℂ =
      (pathConfigWeight m (k + 1) γ : ℂ) * (((pL m * pW m r : ℝ) : ℂ)⁻¹ *
          ∑ s : Fin (m - 1) with IsPathAdj r s, (pW m s : ℂ) * c (k + 2) s) := by
    change ⟪Ω, (oneSidedTLHom hm (k + 2) (xn (k + 2)) * oneSidedTLHom hm (k + 1) pγ) Ω⟫_ℂ = _
    rw [← oneSidedTLHom_strandIncl hm pγ, ← map_mul, inner_oneSidedTLHom, pathRep_eq_toEuclideanCLM,
      pathState_toEuclideanCLM, map_mul, pathMatrixRep_strandIncl, hpγ]
    have hdiag2 := (condExp_center_diag hm hz (k + 2) (hxn (k + 2))).1
    have hterm : ∀ ξ : CP m (k + 2),
        (pathMatrixRep hm (k + 2) (xn (k + 2)) * cPathExtend (Matrix.single γ γ (1 : ℂ))) ξ ξ =
          if cPathInit ξ = γ then c (k + 2) (ξ.1 (Fin.last (k + 2))) else 0 := fun ξ ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single ξ (fun _ _ hη ↦ by
        rw [hdiag2 ξ _ hη.symm, zero_mul]) (by simp)]
      simp only [cPathExtend_apply, ite_true, Matrix.single_apply, and_self]
      by_cases hinit : cPathInit ξ = γ <;> simp [hinit, hc (k + 2) ξ, Ne.symm]
    simp only [hterm, mul_ite, mul_zero, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij' (fun ξ _ ↦ ξ.1 (Fin.last (k + 2)))
      (fun s hs ↦ cPathSnoc γ s (hγ.symm ▸ (Finset.mem_filter.mp hs).2))
      (fun ξ hξ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hγ, ← (Finset.mem_filter.mp hξ).2, cPathInit_apply]; exact ξ.2.2 (Fin.last (k + 1))⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, cPathInit_snoc _ _ _⟩)
      (fun ξ hξ ↦ cPath_ext ((cPathInit_snoc _ _ _).trans (Finset.mem_filter.mp hξ).2.symm)
        (cPathSnoc_last _ _ _)) (fun _ _ ↦ cPathSnoc_last _ _ _) (fun ξ _ ↦ ?_)
    have hwt : pathConfigWeight m (k + 2) ξ = pathConfigWeight m (k + 1) γ *
        (pL m * pW m r)⁻¹ * pW m (ξ.1 (Fin.last (k + 2))) := by
      rw [pathConfigWeight_def, pathConfigWeight_def, hγ, pow_succ]
      have := (pathVertexWeight_pos r).ne'; have := (pathLoopParam_pos hm).ne'
      have := (pathVertexWeight_pos (⟨0, by omega⟩ : Fin (m - 1))).ne'; field_simp
    rw [hwt]; push_cast; ring
  rw [hLHS, hRHS] at htr_eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pathConfigWeight_pos hm γ).ne') htr_eq
private lemma isFactor_oneSidedAlg {m : ℕ} (hm : 3 ≤ m) (hm4 : 4 ≤ m) :
    (oneSidedAlg hm).IsFactor := by
  set Ω := biInfΩ hm; have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  rw [isFactor_iff, eq_bot_iff]; intro z hz; rw [mem_center_iff] at hz
  have hz_tot := oneSidedAlg_le_biInfTotalAlg hm hz.1
  let zn n := tracialCondExp hΩ (stageVNA_le_biInfTotalAlg hm n) ⟨z, hz_tot⟩
  let xn n := ((mem_stageVNA_iff hm n (zn n).1).mp (zn n).2).choose
  have hxn : ∀ n, oneSidedTLHom hm n (xn n) = (zn n).1 :=
    fun n ↦ ((mem_stageVNA_iff hm n (zn n).1).mp (zn n).2).choose_spec
  let c : ℕ → Fin (m - 1) → ℂ := fun n r ↦ if h : (r : ℕ) ≤ n ∧ (r : ℕ) % 2 = n % 2 then
    pathMatrixRep hm n (xn n) (exists_coxeterPath_last hm h.1 h.2).choose
      (exists_coxeterPath_last hm h.1 h.2).choose else 0
  have hZn_eq : ∀ n (γ : CP m n), pathMatrixRep hm n (xn n) γ γ = c n (γ.1 (Fin.last n)) :=
    fun n γ ↦ by
      have hpar := coxeterPath_le_and_parity γ; simp only [c, hpar, and_self, ↓reduceDIte]
      exact (condExp_center_diag hm hz n (hxn n)).2 γ _
        (exists_coxeterPath_last hm hpar.1 hpar.2).choose_spec.symm
  have hc_bound : ∀ n r, ‖c n r‖ ≤ ‖z‖ := fun n r ↦ by
    dsimp only [c]; split_ifs with h; · exact condExp_center_bound hm hz n (hxn n) _
    · simp [norm_nonneg]
  have hc_harm : ∀ n ≥ m, ∀ r : Fin (m - 1), (r : ℕ) % 2 = n % 2 →
      c n r = ((pL m * pW m r : ℝ) : ℂ)⁻¹ *
        ∑ s : Fin (m - 1) with IsPathAdj r s, (pW m s : ℂ) * c (n + 1) s := fun n hn r hpar ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact condExp_center_harmonic hm hz xn hxn c hZn_eq (by omega) hpar
  have hc_const : ∀ n ≥ m, ∀ r₁ r₂ : Fin (m - 1),
      (r₁ : ℕ) % 2 = n % 2 → (r₂ : ℕ) % 2 = n % 2 → c n r₁ = c n r₂ := by
    have hre := harmonic_real_const_on_parity hm4 (fun n r ↦ (c n r).re) (B := ‖z‖)
      (fun n r ↦ le_trans (Complex.abs_re_le_norm _) (hc_bound n r))
      (fun n hn r hr ↦ by simpa [Complex.mul_re] using congrArg Complex.re (hc_harm n hn r hr))
    have him := harmonic_real_const_on_parity hm4 (fun n r ↦ (c n r).im) (B := ‖z‖)
      (fun n r ↦ le_trans (Complex.abs_im_le_norm _) (hc_bound n r))
      (fun n hn r hr ↦ by simpa [Complex.mul_im] using congrArg Complex.im (hc_harm n hn r hr))
    exact fun n hn r₁ r₂ hr₁ hr₂ ↦ Complex.ext (hre n hn r₁ r₂ hr₁ hr₂) (him n hn r₁ r₂ hr₁ hr₂)
  set lam : ℂ := ⟪Ω, z Ω⟫_ℂ
  have hzn_scalar : ∀ n ≥ m, (zn n).1 = algebraMap ℂ _ lam := fun n hn ↦ by
    obtain ⟨γ₀, _⟩ := exists_coxeterPath_last hm (n := n) (v := ⟨n % 2, by omega⟩)
      (by dsimp; omega) (by simp)
    set μ := c n (γ₀.1 (Fin.last n))
    have hZ_eq : pathMatrixRep hm n (xn n) = μ • (1 : Matrix _ _ ℂ) := by
      ext γ₁ γ₂; by_cases heq : γ₁ = γ₂
      · subst heq; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hZn_eq]
        exact hc_const n hn _ _ (coxeterPath_le_and_parity γ₁).2 (coxeterPath_le_and_parity γ₀).2
      · simp only [Matrix.smul_apply, Matrix.one_apply_ne heq, smul_zero]
        exact (condExp_center_diag hm hz n (hxn n)).1 γ₁ γ₂ heq
    have hzn_μ : (zn n).1 = algebraMap ℂ _ μ := by
      rw [← hxn n, ← sub_eq_zero, Algebra.algebraMap_eq_smul_one, ← map_one (oneSidedTLHom hm n),
        ← map_smul, ← map_sub, oneSidedTLHom_eq_zero_iff hm n, map_sub, map_smul, map_one, hZ_eq,
        sub_self]
    have htr := vectorTrace_tracialCondExp hΩ (stageVNA_le_biInfTotalAlg hm n) ⟨z, hz_tot⟩
    simp only [vectorTrace_apply] at htr; change ⟪Ω, (zn n).1 Ω⟫_ℂ = lam at htr
    rw [hzn_μ, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ.norm_eq_one] at htr
    rw [hzn_μ, show μ = lam by simpa using htr]
  rw [mem_bot]; refine ⟨lam, ?_⟩; set w := z - algebraMap ℂ _ lam
  have hw_mem : w ∈ oneSidedAlg hm := sub_mem hz.1 (algebraMap_mem _ lam)
  let C : Set (BiInfH hm →L[ℂ] BiInfH hm) := ⋃ n : ℕ, (stageVNA hm (n + m) : Set _)
  have h0 : ∀ x ∈ stageVNA hm (0 + m), x ∈ C := fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩
  let S₀ : StarSubalgebra ℂ (BiInfH hm →L[ℂ] BiInfH hm) :=
    { carrier := C, one_mem' := h0 1 (one_mem _), zero_mem' := h0 0 (zero_mem _)
      algebraMap_mem' := fun c ↦ h0 _ (algebraMap_mem _ c)
      mul_mem' := fun ha hb ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max i j, mul_mem (stageVNA_mono hm (by omega) hi)
          (stageVNA_mono hm (by omega) hj)⟩
      add_mem' := fun ha hb ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max i j, add_mem (stageVNA_mono hm (by omega) hi)
          (stageVNA_mono hm (by omega) hj)⟩
      star_mem' := fun ha ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
  have hw_S₀ : ∀ s ∈ S₀, ⟪s Ω, w Ω⟫_ℂ = 0 := fun s hs ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
    have hproj : ((stageVNA hm (n + m)).cyclicSubspace Ω).starProjection (z Ω) =
        (algebraMap ℂ (BiInfH hm →L[ℂ] BiInfH hm) lam) Ω := by
      rw [← hzn_scalar (n + m) (by omega)]
      exact (tracialCondExp_apply_vec hΩ (stageVNA_le_biInfTotalAlg hm (n + m)) ⟨z, hz_tot⟩).symm
    have horth := Submodule.sub_starProjection_mem_orthogonal
      (K := (stageVNA hm (n + m)).cyclicSubspace Ω) (z Ω)
    rw [hproj] at horth
    exact (Submodule.mem_orthogonal _ _).mp horth (s Ω) (apply_mem_cyclicSubspace hn Ω)
  have hw_bi : w ∈ (S₀ : Set _).centralizer.centralizer := by
    have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
    have hle_S₀ : oneSidedAlg hm ≤ adjoin (S₀ : Set _) := adjoin_le_iff.mpr <| by
      rintro _ ⟨k, rfl⟩
      refine subset_adjoin _ (Set.mem_iUnion.mpr ⟨k + 2, (mem_stageVNA_iff hm _ _).mpr
        ⟨(pL m : ℂ)⁻¹ • e (pL m : ℂ) ⟨k, by omega⟩, by
          change oneSidedTLHom hm (k + 2 + m) _ = _
          rw [map_smul, oneSidedTLHom_e, smul_smul, inv_mul_cancel₀ hδ, one_smul]⟩⟩)
    have h := hle_S₀ hw_mem; rwa [← SetLike.mem_coe, coe_adjoin, star_union_eq_self] at h
  have hw_zero_vec : w Ω = 0 :=
    norm_eq_zero.mp <| le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      obtain ⟨s, hs, happrox⟩ := (mem_bicommutant_iff_strong_approx S₀ w).mp hw_bi 1 ![Ω] hε
      have h0 : ‖w Ω - s Ω‖ < ε := by simpa using happrox 0
      have hsq : ‖w Ω‖ ^ 2 ≤ ‖w Ω‖ * ‖w Ω - s Ω‖ := by
        rw [show ‖w Ω‖ ^ 2 = ‖⟪w Ω - s Ω, w Ω⟫_ℂ‖ by
          rw [inner_sub_left, hw_S₀ s hs, sub_zero, inner_self_eq_norm_sq_to_K, norm_pow]; simp,
          mul_comm]; exact norm_inner_le_norm (𝕜 := ℂ) (w Ω - s Ω) (w Ω)
      by_cases hw0 : ‖w Ω‖ = 0; · linarith
      · rw [sq] at hsq; exact le_of_mul_le_mul_left (by nlinarith [norm_nonneg (w Ω)])
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0))) (norm_nonneg _)
  exact (sub_eq_zero.mp (hΩ.isSeparatingVector (oneSidedAlg_le_biInfTotalAlg hm hw_mem)
    hw_zero_vec)).symm
private lemma not_finiteDimensional_oneSidedAlg {m : ℕ} (hm : 3 ≤ m) (hm4 : 4 ≤ m) :
    ¬ FiniteDimensional ℂ (oneSidedAlg hm) := by
  intro hfin; set k := Module.finrank ℂ (oneSidedAlg hm) + 1
  let zz : (Fin k → Bool) → CP m (2 * k + 1) := fun b ↦
    ⟨fun t ↦ if t.1 % 2 = 1 then ⟨1, by omega⟩ else if t.1 = 0 then ⟨0, by omega⟩
      else if b ⟨t.1 / 2 - 1, by omega⟩ then ⟨2, by omega⟩ else ⟨0, by omega⟩,
      ⟨by simp, fun t ↦ by
        rw [isPathAdj_iff]; dsimp only; simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> simp <;> omega⟩⟩
  have hzz_inj : Function.Injective zz := fun b₁ b₂ h ↦ funext fun j ↦ by
    have hval := congrArg (fun γ : CP m (2 * k + 1) ↦ (γ.1 ⟨2 * j.1 + 2, by omega⟩ : ℕ)) h
    dsimp only [zz] at hval
    have hidx : (⟨(2 * j.1 + 2) / 2 - 1, by omega⟩ : Fin k) = j := by ext; dsimp; omega
    simp only [show (2 * j.1 + 2) % 2 ≠ 1 by omega, ↓reduceIte,
      show 2 * j.1 + 2 ≠ 0 by omega, hidx] at hval
    cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp_all
  have hex : ∀ b : Fin k → Bool, ∃ x : TLm m (2 * k + 1),
      pathMatrixRep hm (2 * k + 1) x = Matrix.single (zz b) (zz b) 1 :=
    fun b ↦ single_mem_range_pathMatrixRep hm (2 * k + 1) (zz b) (zz b) rfl
  let P : (Fin k → Bool) → oneSidedAlg hm := fun b ↦
    ⟨oneSidedTLHom hm (2 * k + 1) (hex b).choose, oneSidedTLHom_mem_oneSidedAlg hm (2 * k + 1) _⟩
  have hP_mul : ∀ b₁ b₂, P b₁ * P b₂ = if b₁ = b₂ then P b₁ else 0 := fun b₁ b₂ ↦ by
    apply Subtype.ext; split_ifs with heq
    · subst heq; change oneSidedTLHom hm _ _ * oneSidedTLHom hm _ _ = oneSidedTLHom hm _ _
      rw [← map_mul, ← sub_eq_zero, ← map_sub, oneSidedTLHom_eq_zero_iff hm _, map_sub, map_mul,
        (hex b₁).choose_spec, show Matrix.single (zz b₁) (zz b₁) (1 : ℂ) *
            Matrix.single (zz b₁) (zz b₁) (1 : ℂ) = Matrix.single (zz b₁) (zz b₁) (1 : ℂ) by
          ext a c; simp only [Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single (zz b₁) (fun z _ hz ↦ by simp [hz.symm]) (by simp)]
          by_cases ha : zz b₁ = a <;> by_cases hc : zz b₁ = c <;> simp [ha, hc], sub_self]
    · change oneSidedTLHom hm _ _ * oneSidedTLHom hm _ _ = 0
      rw [← map_mul, oneSidedTLHom_eq_zero_iff hm _, map_mul, (hex b₁).choose_spec,
        (hex b₂).choose_spec]
      ext a c; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with h1 h2; · exact absurd (hzz_inj (h1.2.trans h2.1.symm)) heq
      all_goals simp
  have hP_ne : ∀ b, P b ≠ 0 := fun b h0 ↦ by
    have h2 := (oneSidedTLHom_eq_zero_iff hm _ _).mp (congrArg Subtype.val h0)
    rw [(hex b).choose_spec] at h2; have := congrArg (fun M ↦ M (zz b) (zz b)) h2; simp at this
  have hlin : LinearIndependent ℂ P := Fintype.linearIndependent_iff.mpr fun g hg b₀ ↦ by
    have hmul := congrArg (fun x : oneSidedAlg hm ↦ x * P b₀) hg
    simp only [Finset.sum_mul, smul_mul_assoc, hP_mul, smul_ite, smul_zero, zero_mul,
      Finset.sum_ite_eq' Finset.univ b₀, Finset.mem_univ, ↓reduceIte, smul_eq_zero] at hmul
    exact hmul.resolve_right (hP_ne b₀)
  have : Module.Finite ℂ (oneSidedAlg hm) := hfin; have hcard := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have := Nat.lt_two_pow_self (n := k); omega
private lemma separableSpace_biInfGNS {m : ℕ} (hm : 3 ≤ m) :
    TopologicalSpace.SeparableSpace (BiInfH hm) := by
  let monom : List (ℤ × Bool) → SP := fun w ↦ (w.map (StarPolynomial.withStar spX)).prod
  let φ : (p : Σ n : ℕ, Fin n → List (ℤ × Bool)) → (Fin p.1 → ℂ) →ₗ[ℂ] BiInfH hm := fun p ↦
    { toFun := fun c ↦ ∑ i, c i • (biInfTrace hm).hilbertClassMap (monom (p.2 i))
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  obtain ⟨D, hD_cnt, hD_sub⟩ : TopologicalSpace.IsSeparable (⋃ p, Set.range (φ p)) :=
    TopologicalSpace.IsSeparable.iUnion fun p ↦
      TopologicalSpace.isSeparable_range (φ p).continuous_of_finiteDimensional
  refine ⟨⟨D, hD_cnt, fun v ↦ closure_minimal ?_ isClosed_closure
    ((biInfTrace hm).denseRange_hilbertClassMap v)⟩⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show a ∈ Submodule.span ℂ (Set.range monom) by
      rw [show Submodule.span ℂ (Set.range monom) = ⊤ from
        StarPolynomial.span_range_list_prod_withStar]; trivial)
  let e := c.support.equivFin
  refine hD_sub (Set.mem_iUnion.mpr ⟨⟨c.support.card, fun i ↦ (e.symm i).1⟩,
    ⟨fun i ↦ c (e.symm i).1, ?_⟩⟩)
  change ∑ i, c (e.symm i).1 • (biInfTrace hm).hilbertClassMap (monom (e.symm i).1) = _
  rw [Finsupp.sum, map_sum, ← Finset.sum_coe_sort c.support]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ by rw [map_smul]
private lemma exists_isTypeII1Factor_oneSidedAlg {m : ℕ} (hm : 3 ≤ m) (hm4 : 4 ≤ m) :
    ∃ D : oneSidedAlg hm → ℝ≥0∞, StarProjection.IsTypeII1Factor (oneSidedAlg hm) D := by
  have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  have : Nontrivial (BiInfH hm) := ⟨⟨biInfΩ hm, 0, fun h ↦ by
    have := hΩ.norm_eq_one; rw [h, norm_zero] at this; norm_num at this⟩⟩
  have hpc := (isFactor_oneSidedAlg hm hm4).isProjectionCentral
  let τ := (oneSidedAlg hm).vectorTrace (biInfΩ hm)
  have hτ_tr : τ.IsTracialState := ⟨by simpa [τ, vectorTrace_apply] using
    hΩ.isTracialState_vectorTrace.1, fun a b ↦ by
      simpa [τ, vectorTrace_apply] using (hΩ.tracial
        ⟨a.1, oneSidedAlg_le_biInfTotalAlg hm a.2⟩ ⟨b.1, oneSidedAlg_le_biInfTotalAlg hm b.2⟩)⟩
  have hτ_faith : τ.IsFaithful := fun a ha ↦ Subtype.ext <|
    congrArg (Subtype.val : biInfTotalAlg hm → _) <| hΩ.isFaithful_vectorTrace
      ⟨a.1, oneSidedAlg_le_biInfTotalAlg hm a.2⟩ (by simpa [τ, vectorTrace_apply] using ha)
  have hfin := isProjectionFinite_of_isTracialState_isFaithful hτ_tr hτ_faith
  exact exists_isTypeII1Factor_of_isProjectionFinite hpc
    (isDiffuse_of_not_finiteDimensional hpc hfin (not_finiteDimensional_oneSidedAlg hm hm4)) hfin

private lemma pathState_pathRep_tlLeftIncl_mul_e_zero {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (b : TLm m (n + 1)) :
    pathState hm (n + 2) (pathRepCoxeterPathAlgebra hm (n + 2)
        (tlLeftIncl (n + 1) b * ((pL m : ℂ)⁻¹ • e (pL m : ℂ) ⟨0, by omega⟩))) =
      (pathIndexParam m : ℂ)⁻¹ * pathState hm (n + 1) (pathRepCoxeterPathAlgebra hm (n + 1) b) := by
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  have hδsq : (pL m : ℂ) * (pL m : ℂ) = (pathIndexParam m : ℂ) := by
    norm_cast; rw [← sq, pathLoopParam_sq]
  have h1 := isMarkovTrace_tlLeftIncl_mul_e_zero (isMarkovTrace_pathMarkovTrace hm).1 n b
  simp only [pathMarkovTrace_apply] at h1
  rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero (n + 2) hδ)
  set X := pathState hm (n + 2)
    (pathRepCoxeterPathAlgebra hm (n + 2) (tlLeftIncl (n + 1) b * e (pL m : ℂ) ⟨0, by omega⟩))
  rw [show (pL m : ℂ) ^ (n + 2) * ((pL m : ℂ)⁻¹ * X) = (pL m : ℂ)⁻¹ * ((pL m : ℂ) ^ (n + 2) * X)
      by ring, h1, ← hδsq, pow_succ, pow_succ]
  field_simp; dsimp only [pL]; ring
private noncomputable def shift2TLHom {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    TLm m n →⋆ₐ[ℂ] (BiInfH hm →L[ℂ] BiInfH hm) :=
  ((gnsShiftUnitary hm).symm.conjStarAlgEquiv.toStarAlgHom.comp
    (gnsShiftUnitary hm).symm.conjStarAlgEquiv.toStarAlgHom).comp (oneSidedTLHom hm n)
private lemma biInf_sae_smul {m : ℕ} (hm : 3 ≤ m)
    (f : (BiInfH hm →L[ℂ] BiInfH hm) ≃⋆ₐ[ℂ] (BiInfH hm →L[ℂ] BiInfH hm))
    (c : ℂ) (x : BiInfH hm →L[ℂ] BiInfH hm) : f (c • x) = c • f x :=
  f.toAlgEquiv.toLinearEquiv.map_smul c x
private lemma shift2TLHom_e {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (i : Fin (n - 1)) :
    shift2TLHom hm n (e (pL m : ℂ) i) = (pL m : ℂ) • biInfRep hm (spX ((i.1 : ℤ) - 2)) := by
  change (gnsShiftUnitary hm).symm.conjStarAlgEquiv
    ((gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm n (e (pL m : ℂ) i))) = _
  rw [oneSidedTLHom_e, biInf_sae_smul, biInf_sae_smul, gnsShiftUnitary_symm_conj,
    show spShift.symm (spX (i.1 : ℤ)) = spX ((i.1 : ℤ) - 1) by simp [spShift],
    gnsShiftUnitary_symm_conj,
    show spShift.symm (spX ((i.1 : ℤ) - 1)) = spX ((i.1 : ℤ) - 2) by simp [spShift]; ring_nf]
private lemma shift2TLHom_tlLeftIncl {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    shift2TLHom hm (n + 1) (tlLeftIncl n x) =
      (gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm n x) :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext
    (F := (shift2TLHom hm (n + 1)).toAlgHom.comp (tlLeftIncl n).toAlgHom)
    (G := (gnsShiftUnitary hm).symm.conjStarAlgEquiv.toStarAlgHom.toAlgHom.comp
      (oneSidedTLHom hm n).toAlgHom) fun i ↦ by
      change shift2TLHom hm (n + 1) (tlLeftIncl n (e (pL m : ℂ) i)) =
        (gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm n (e (pL m : ℂ) i))
      rw [tlLeftIncl_e, shift2TLHom_e, oneSidedTLHom_e, biInf_sae_smul, gnsShiftUnitary_symm_conj,
        show spShift.symm (spX (i.1 : ℤ)) = spX ((i.1 : ℤ) - 1) by simp [spShift]]
      congr 3; push_cast; ring) x
private lemma shift2TLHom_tlLeftIncl_two {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    shift2TLHom hm (n + 2) (tlLeftIncl (n + 1) (tlLeftIncl n x)) = oneSidedTLHom hm n x :=
  DFunLike.congr_fun (TemperleyLieb.hom_ext
    (F := (shift2TLHom hm (n + 2)).toAlgHom.comp
      ((tlLeftIncl (n + 1)).toAlgHom.comp (tlLeftIncl n).toAlgHom))
    (G := (oneSidedTLHom hm n).toAlgHom) fun i ↦ by
      change shift2TLHom hm (n + 2) (tlLeftIncl (n + 1) (tlLeftIncl n (e (pL m : ℂ) i))) =
        oneSidedTLHom hm n (e (pL m : ℂ) i)
      rw [tlLeftIncl_e, tlLeftIncl_e, shift2TLHom_e, oneSidedTLHom_e]; congr 3; push_cast; ring) x
private lemma inner_shift2TLHom {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (x : TLm m n) :
    ⟪biInfΩ hm, shift2TLHom hm n x (biInfΩ hm)⟫_ℂ =
      pathState hm n (pathRepCoxeterPathAlgebra hm n x) := by
  change ⟪biInfΩ hm, (gnsShiftUnitary hm).symm.conjStarAlgEquiv
    ((gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm n x)) (biInfΩ hm)⟫_ℂ = _
  rw [inner_conj_gnsShiftUnitary_symm, inner_conj_gnsShiftUnitary_symm, inner_oneSidedTLHom]
private lemma biInf_sah_smul {m : ℕ} (hm : 3 ≤ m) {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (f : A →⋆ₐ[ℂ] (BiInfH hm →L[ℂ] BiInfH hm)) (c : ℂ) (x : A) : f (c • x) = c • f x :=
  f.toAlgHom.toLinearMap.map_smul c x
private lemma biInf_sah_mul {m : ℕ} (hm : 3 ≤ m) {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (f : A →⋆ₐ[ℂ] (BiInfH hm →L[ℂ] BiInfH hm)) (x y : A) : f (x * y) = f x * f y :=
  f.map_mul' x y
private noncomputable abbrev algOneDenseCarrier {m : ℕ} (hm : 3 ≤ m) :
    Set (BiInfH hm →L[ℂ] BiInfH hm) :=
  ⋃ n : ℕ, ((gnsShiftUnitary hm).symm.conjStarAlgEquiv ''
    SetLike.coe (oneSidedTLHom hm (n + 2)).range)
private noncomputable def algOneDenseSubalg {m : ℕ} (hm : 3 ≤ m) :
    StarSubalgebra ℂ (BiInfH hm →L[ℂ] BiInfH hm) where
  carrier := algOneDenseCarrier hm
  one_mem' := Set.mem_iUnion.mpr ⟨0, ⟨(1 : BiInfH hm →L[ℂ] BiInfH hm),
    ⟨1, (oneSidedTLHom hm 2).map_one⟩,
    (gnsShiftUnitary hm).symm.conjStarAlgEquiv.map_one⟩⟩
  zero_mem' := Set.mem_iUnion.mpr ⟨0, ⟨(0 : BiInfH hm →L[ℂ] BiInfH hm),
    ⟨0, (oneSidedTLHom hm 2).map_zero⟩,
    (gnsShiftUnitary hm).symm.conjStarAlgEquiv.map_zero⟩⟩
  algebraMap_mem' c := Set.mem_iUnion.mpr ⟨0, ⟨algebraMap ℂ (BiInfH hm →L[ℂ] BiInfH hm) c,
    ⟨algebraMap ℂ (TLm m 2) c, (oneSidedTLHom hm 2).commutes c⟩,
    (gnsShiftUnitary hm).symm.conjStarAlgEquiv.toAlgEquiv.commutes c⟩⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨i, a₀, ha₀, rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, b₀, hb₀, rfl⟩ := Set.mem_iUnion.mp hb
    refine Set.mem_iUnion.mpr ⟨max i j, ⟨a₀ * b₀, mul_mem ?_ ?_,
      (gnsShiftUnitary hm).symm.conjStarAlgEquiv.map_mul' a₀ b₀⟩⟩
    · exact (mem_stageVNA_iff hm _ a₀).mp (stageVNA_mono hm (by omega)
        ((mem_stageVNA_iff hm _ a₀).mpr ha₀))
    · exact (mem_stageVNA_iff hm _ b₀).mp (stageVNA_mono hm (by omega)
        ((mem_stageVNA_iff hm _ b₀).mpr hb₀))
  add_mem' {a b} ha hb := by
    obtain ⟨i, a₀, ha₀, rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, b₀, hb₀, rfl⟩ := Set.mem_iUnion.mp hb
    refine Set.mem_iUnion.mpr ⟨max i j, ⟨a₀ + b₀, add_mem ?_ ?_,
      (gnsShiftUnitary hm).symm.conjStarAlgEquiv.map_add' a₀ b₀⟩⟩
    · exact (mem_stageVNA_iff hm _ a₀).mp (stageVNA_mono hm (by omega)
        ((mem_stageVNA_iff hm _ a₀).mpr ha₀))
    · exact (mem_stageVNA_iff hm _ b₀).mp (stageVNA_mono hm (by omega)
        ((mem_stageVNA_iff hm _ b₀).mpr hb₀))
  star_mem' {a} ha := by
    obtain ⟨i, a₀, ha₀, rfl⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, ⟨star a₀, star_mem ha₀,
      (gnsShiftUnitary hm).symm.conjStarAlgEquiv.map_star' a₀⟩⟩
private lemma mem_algOneDenseSubalg_iff {m : ℕ} (hm : 3 ≤ m)
    (s : BiInfH hm →L[ℂ] BiInfH hm) :
    s ∈ algOneDenseSubalg hm ↔
      ∃ (n : ℕ) (x : TLm m (n + 2)),
        (gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x) = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨n, x, hx⟩ ↦ Set.mem_iUnion.mpr ⟨n, ⟨_, ⟨x, rfl⟩, hx⟩⟩⟩
  change s ∈ algOneDenseCarrier hm at hs
  obtain ⟨n, _, ⟨x, rfl⟩, hx⟩ := Set.mem_iUnion.mp hs
  exact ⟨n, x, hx⟩
private lemma algOneDenseSubalg_le_alg_one {m : ℕ} (hm : 3 ≤ m)
    {s : BiInfH hm →L[ℂ] BiInfH hm} (hs : s ∈ algOneDenseSubalg hm) :
    s ∈ (discreteTowerRaw hm).alg 1 := by
  obtain ⟨n, x, rfl⟩ := (mem_algOneDenseSubalg_iff hm s).mp hs
  have hx0 : oneSidedTLHom hm (n + 2) x ∈ (discreteTowerRaw hm).alg 0 :=
    (discreteTowerRaw_alg_zero_eq_oneSided hm).symm ▸ oneSidedTLHom_mem_oneSidedAlg hm (n + 2) x
  rw [discreteTowerRaw_alg_eq_map_succ hm 0, mem_mapLinearIsometryEquiv_iff] at hx0; exact hx0
private lemma alg_one_mem_bicommutant_dense {m : ℕ} (hm : 3 ≤ m)
    {a : BiInfH hm →L[ℂ] BiInfH hm} (ha : a ∈ (discreteTowerRaw hm).alg 1) :
    a ∈ (algOneDenseSubalg hm : Set (BiInfH hm →L[ℂ] BiInfH hm)).centralizer.centralizer := by
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  have hle : (discreteTowerRaw hm).alg 1 ≤
      adjoin (algOneDenseSubalg hm : Set (BiInfH hm →L[ℂ] BiInfH hm)) :=
    adjoin_le_iff.mpr <| by
      rintro _ ⟨z, hz, rfl⟩; set k := (z + 1).toNat; have hk : (k : ℤ) - 1 = z := by omega
      refine subset_adjoin _ ((mem_algOneDenseSubalg_iff hm _).mpr
        ⟨k, (pL m : ℂ)⁻¹ • e (pL m : ℂ) (Fin.last k), ?_⟩)
      rw [biInf_sah_smul hm, oneSidedTLHom_e,
        Fin.val_last, smul_smul, inv_mul_cancel₀ hδ, one_smul, gnsShiftUnitary_symm_conj,
        show spShift.symm (spX (k : ℤ)) = spX ((k : ℤ) - 1) by simp [spShift], hk]
  have h := hle ha; rwa [← SetLike.mem_coe, coe_adjoin, star_union_eq_self] at h
private lemma discreteTowerRaw_hmarkov {m : ℕ} (hm : 3 ≤ m)
    {a : BiInfH hm →L[ℂ] BiInfH hm} (ha : a ∈ (discreteTowerRaw hm).alg 1) :
    ⟪biInfΩ hm, (a * biInfRep hm (spX (-2))) (biInfΩ hm)⟫_ℂ =
      (pathIndexParam m : ℂ)⁻¹ * ⟪biInfΩ hm, a (biInfΩ hm)⟫_ℂ := by
  set Ω := biInfΩ hm; set e₂ := biInfRep hm (spX (-2))
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  have hdense : ∀ s ∈ algOneDenseSubalg hm,
      ⟪Ω, (s * e₂) Ω⟫_ℂ = (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, s Ω⟫_ℂ := fun s hs ↦ by
    obtain ⟨n, x, rfl⟩ := (mem_algOneDenseSubalg_iff hm s).mp hs
    have he₂ : e₂ = shift2TLHom hm (n + 3) ((pL m : ℂ)⁻¹ • e (pL m : ℂ) ⟨0, by omega⟩) := by
      rw [biInf_sah_smul hm, shift2TLHom_e, smul_smul, inv_mul_cancel₀ hδ, one_smul]; dsimp [e₂]
    change ⟪Ω, ((gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x) * e₂) Ω⟫_ℂ =
      (pathIndexParam m : ℂ)⁻¹ *
        ⟪Ω, ((gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x)) Ω⟫_ℂ
    rw [← shift2TLHom_tlLeftIncl hm (n + 2) x, he₂]
    change ⟪Ω, (shift2TLHom hm (n + 3) (tlLeftIncl (n + 2) x) *
        shift2TLHom hm (n + 3) ((pL m : ℂ)⁻¹ • e (pL m : ℂ) ⟨0, by omega⟩)) Ω⟫_ℂ = _
    rw [← biInf_sah_mul hm (shift2TLHom hm (n + 3)),
      inner_shift2TLHom, pathState_pathRep_tlLeftIncl_mul_e_zero hm (n + 1) x,
      shift2TLHom_tlLeftIncl, inner_conj_gnsShiftUnitary_symm, inner_oneSidedTLHom]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  set C : ℝ := 1 + (pathIndexParam m)⁻¹
  have hC : 0 < C := by have := pathIndexParam_pos hm; positivity
  obtain ⟨s, hs, hap⟩ := (mem_bicommutant_iff_strong_approx (algOneDenseSubalg hm) a).mp
    (alg_one_mem_bicommutant_dense hm ha) 2 ![Ω, e₂ Ω] (div_pos hε hC)
  have h0 : ‖a Ω - s Ω‖ < ε / C := by simpa using hap 0
  have h1 : ‖a (e₂ Ω) - s (e₂ Ω)‖ < ε / C := by simpa using hap 1
  have hΩ1 : ‖Ω‖ = 1 := (isTracialCyclicVector_biInfTotalAlg hm).norm_eq_one
  have hs_mk : ⟪Ω, s (e₂ Ω)⟫_ℂ = (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, s Ω⟫_ℂ := hdense s hs
  rw [dist_eq_norm, show ⟪Ω, (a * e₂) Ω⟫_ℂ - (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, a Ω⟫_ℂ =
      ⟪Ω, a (e₂ Ω) - s (e₂ Ω)⟫_ℂ - (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, a Ω - s Ω⟫_ℂ by
        rw [inner_sub_right, inner_sub_right, hs_mk]; change ⟪Ω, a (e₂ Ω)⟫_ℂ - _ = _; ring]
  have hβnn : 0 ≤ (pathIndexParam m)⁻¹ := inv_nonneg.mpr (pathIndexParam_pos hm).le
  have hL : ‖⟪Ω, a (e₂ Ω) - s (e₂ Ω)⟫_ℂ‖ ≤ ‖a (e₂ Ω) - s (e₂ Ω)‖ := by
    simpa [hΩ1] using norm_inner_le_norm (𝕜 := ℂ) Ω (a (e₂ Ω) - s (e₂ Ω))
  have hR : ‖(pathIndexParam m : ℂ)⁻¹ * ⟪Ω, a Ω - s Ω⟫_ℂ‖ ≤ (pathIndexParam m)⁻¹ * ‖a Ω - s Ω‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pathIndexParam_pos hm).le]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hΩ1] using norm_inner_le_norm (𝕜 := ℂ) Ω (a Ω - s Ω)) hβnn
  calc ‖⟪Ω, a (e₂ Ω) - s (e₂ Ω)⟫_ℂ - (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, a Ω - s Ω⟫_ℂ‖
      ≤ ‖⟪Ω, a (e₂ Ω) - s (e₂ Ω)⟫_ℂ‖ + ‖(pathIndexParam m : ℂ)⁻¹ * ⟪Ω, a Ω - s Ω⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ε / C + (pathIndexParam m)⁻¹ * (ε / C) := by linarith [mul_le_mul_of_nonneg_left h0.le hβnn]
    _ = ε := by rw [show ε / C + (pathIndexParam m)⁻¹ * (ε / C) = C * (ε / C) by ring]; field_simp
private lemma discreteTowerRaw_hcov_dense {m : ℕ} (hm : 3 ≤ m)
    {s : BiInfH hm →L[ℂ] BiInfH hm} (hs : s ∈ algOneDenseSubalg hm) :
    biInfRep hm (spX (-2)) * s * biInfRep hm (spX (-2)) =
      (tracialCondExp (isTracialCyclicVector_biInfTotalAlg hm)
        (discreteTowerRaw_alg_le_biInfTotalAlg hm 0)
        ⟨s, discreteTowerRaw_alg_le_biInfTotalAlg hm 1
          (algOneDenseSubalg_le_alg_one hm hs)⟩).1 *
        biInfRep hm (spX (-2)) := by
  have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  have hle0 := discreteTowerRaw_alg_le_biInfTotalAlg hm 0
  have hle1 := discreteTowerRaw_alg_le_biInfTotalAlg hm 1
  set Ω := biInfΩ hm; set e₂ := biInfRep hm (spX (-2))
  have he₂_def : e₂ = biInfRep hm (spX (-2)) := rfl
  have hΩ_def : Ω = biInfΩ hm := rfl
  have hδ : (pL m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
  have hβ0 : (pathIndexParam m : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (pathIndexParam_pos hm).ne')
  have hle2 := discreteTowerRaw_alg_le_biInfTotalAlg hm 2
  have hcomm0 : ∀ b ∈ (discreteTowerRaw hm).alg 0, b * e₂ = e₂ * b := fun b hb ↦
    mem_commutant_iff.mp ((discreteTowerRaw hm).proj_mem_commutant 0) b hb
  obtain ⟨n, x, rfl⟩ := (mem_algOneDenseSubalg_iff hm s).mp hs
  obtain ⟨u, hu⟩ := tl_left_sandwich n x
  have hphi := congrArg (shift2TLHom hm (n + 3)) hu
  rw [biInf_sah_mul hm (shift2TLHom hm (n + 3)), biInf_sah_mul hm (shift2TLHom hm (n + 3)),
    biInf_sah_mul hm (shift2TLHom hm (n + 3)), shift2TLHom_e, shift2TLHom_tlLeftIncl,
    shift2TLHom_tlLeftIncl_two] at hphi
  rw [show biInfRep hm (spX (((⟨0, by omega⟩ : Fin (n + 2)).1 : ℤ) - 2)) = e₂ by
    rw [he₂_def]; norm_num] at hphi
  set r : BiInfH hm →L[ℂ] BiInfH hm := (pL m : ℂ)⁻¹ • oneSidedTLHom hm (n + 1) u
  have hr_mem : r ∈ (discreteTowerRaw hm).alg 0 :=
    (discreteTowerRaw_alg_zero_eq_oneSided hm).symm ▸
      ((oneSidedAlg hm).smul_mem (oneSidedTLHom_mem_oneSidedAlg hm (n + 1) u) (pL m : ℂ)⁻¹)
  have hre : e₂ * ((gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x)) * e₂ =
      r * e₂ := by
    have h1 : (pL m : ℂ) • (e₂ *
        ((gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x)) * e₂) =
        oneSidedTLHom hm (n + 1) u * e₂ := by
      apply smul_right_injective (BiInfH hm →L[ℂ] BiInfH hm) hδ
      simpa only [smul_mul_assoc, mul_smul_comm, smul_smul] using hphi
    have h2 := congrArg ((pL m : ℂ)⁻¹ • ·) h1; dsimp only [r]
    simpa only [smul_smul, inv_mul_cancel₀ hδ, one_smul, smul_mul_assoc] using h2
  let s₁ : (discreteTowerRaw hm).alg 1 :=
    ⟨(gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x),
      algOneDenseSubalg_le_alg_one hm hs⟩
  let es : (discreteTowerRaw hm).alg 0 :=
    tracialCondExp (isTracialCyclicVector_biInfTotalAlg hm)
      (discreteTowerRaw_alg_le_biInfTotalAlg hm 0)
      ⟨(gnsShiftUnitary hm).symm.conjStarAlgEquiv (oneSidedTLHom hm (n + 2) x),
        discreteTowerRaw_alg_le_biInfTotalAlg hm 1 (algOneDenseSubalg_le_alg_one hm hs)⟩
  have hre_eq : r = es.1 := by
    have hinner : ∀ b : (discreteTowerRaw hm).alg 0,
        ⟪Ω, (star b.1 * r) Ω⟫_ℂ = ⟪Ω, (star b.1 * es.1) Ω⟫_ℂ := fun b ↦ by
      have hb0 : star b.1 ∈ (discreteTowerRaw hm).alg 0 := star_mem b.2
      have hb1 : star b.1 ∈ (discreteTowerRaw hm).alg 1 :=
        (discreteTowerRaw hm).alg_mono (by omega) hb0
      have hLHS : (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, (star b.1 * r) Ω⟫_ℂ =
          ⟪Ω, (star b.1 * s₁.1 * e₂) Ω⟫_ℂ := by
        have hre' : r * e₂ = e₂ * s₁.1 * e₂ := hre.symm
        rw [hΩ_def, he₂_def, ← discreteTowerRaw_hmarkov hm
          (mul_mem hb1 ((discreteTowerRaw hm).alg_mono (by omega) hr_mem))]
        change ⟪biInfΩ hm, (star b.1 * r * biInfRep hm (spX (-2))) (biInfΩ hm)⟫_ℂ = _
        rw [← hΩ_def, ← he₂_def, mul_assoc, hre', ← mul_assoc, ← mul_assoc, hcomm0 _ hb0, mul_assoc]
        have htr := hΩ.tracial ⟨e₂, hle2 ((discreteTowerRaw hm).proj_mem_alg 0)⟩
          ⟨star b.1 * s₁.1 * e₂, mul_mem (mul_mem (hle1 hb1) (hle1 s₁.2))
            (hle2 ((discreteTowerRaw hm).proj_mem_alg 0))⟩
        change ⟪Ω, (e₂ * (star b.1 * s₁.1 * e₂)) Ω⟫_ℂ = ⟪Ω, (star b.1 * s₁.1 * e₂ * e₂) Ω⟫_ℂ at htr
        rw [show e₂ * star b.1 * (s₁.1 * e₂) = e₂ * (star b.1 * s₁.1 * e₂) by simp only [mul_assoc],
          htr, mul_assoc (star b.1 * s₁.1), he₂_def, (biInfRep_X_proj hm (-2)).1.eq]
      have hRHS : (pathIndexParam m : ℂ)⁻¹ * ⟪Ω, (star b.1 * es.1) Ω⟫_ℂ =
          ⟪Ω, (star b.1 * s₁.1 * e₂) Ω⟫_ℂ := by
        have htr := vectorTrace_tracialCondExp (isTracialCyclicVector_biInfTotalAlg hm)
          (discreteTowerRaw_alg_le_biInfTotalAlg hm 0)
          (inclusion (discreteTowerRaw_alg_le_biInfTotalAlg hm 0) (star b) *
            ⟨s₁.1, discreteTowerRaw_alg_le_biInfTotalAlg hm 1 s₁.2⟩)
        rw [tracialCondExp_mul_left] at htr; simp only [vectorTrace_apply] at htr
        change ⟪Ω, (star b.1 * es.1) Ω⟫_ℂ = ⟪Ω, (star b.1 * s₁.1) Ω⟫_ℂ at htr
        rw [htr, hΩ_def, he₂_def, ← discreteTowerRaw_hmarkov hm (mul_mem hb1 s₁.2)]
      exact mul_left_cancel₀ hβ0 (hLHS.trans hRHS.symm)
    have hdiff0 : (r - es.1) Ω = 0 := by
      let d : (discreteTowerRaw hm).alg 0 := ⟨r - es.1, sub_mem hr_mem es.2⟩
      have h0 := hinner d
      rw [← sub_eq_zero, ← inner_sub_right (𝕜 := ℂ) (E := BiInfH hm), ← sub_apply, ← mul_sub] at h0
      change ⟪Ω, (star d.1 * d.1) Ω⟫_ℂ = 0 at h0
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_zero] at h0; exact h0
    exact sub_eq_zero.mp (hΩ.isSeparatingVector (hle0 (sub_mem hr_mem es.2)) hdiff0)
  rw [hre_eq] at hre; dsimp only [es] at hre; exact hre
private lemma discreteTowerRaw_hcov {m : ℕ} (hm : 3 ≤ m) (a : (discreteTowerRaw hm).alg 1) :
    ∃ ea : (discreteTowerRaw hm).alg 0,
      biInfRep hm (spX (-2)) * a.1 * biInfRep hm (spX (-2)) = ea.1 * biInfRep hm (spX (-2)) := by
  set Ω := biInfΩ hm; set e₂ := biInfRep hm (spX (-2))
  have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  have hle0 := discreteTowerRaw_alg_le_biInfTotalAlg hm 0
  have hle1 := discreteTowerRaw_alg_le_biInfTotalAlg hm 1
  have hle2 := discreteTowerRaw_alg_le_biInfTotalAlg hm 2
  have hcomm0 : ∀ b ∈ (discreteTowerRaw hm).alg 0, b * e₂ = e₂ * b := fun b hb ↦
    mem_commutant_iff.mp ((discreteTowerRaw hm).proj_mem_commutant 0) b hb
  let E₀ : (discreteTowerRaw hm).alg 1 → (discreteTowerRaw hm).alg 0 :=
    fun x ↦ tracialCondExp hΩ hle0 ⟨x.1, hle1 x.2⟩
  refine ⟨E₀ a, ?_⟩
  have hvec : (e₂ * a.1 * e₂) Ω = ((E₀ a).1 * e₂) Ω := eq_of_forall_dist_le fun ε hε ↦ by
    set δ : ℝ := ε / (2 * (‖e₂‖ + 1)); have hδpos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨s, hs, hap⟩ := (mem_bicommutant_iff_strong_approx (algOneDenseSubalg hm) a.1).mp
      (alg_one_mem_bicommutant_dense hm a.2) 2 ![Ω, e₂ Ω] hδpos
    have h0 : ‖a.1 Ω - s Ω‖ < δ := by simpa using hap 0
    have h1 : ‖a.1 (e₂ Ω) - s (e₂ Ω)‖ < δ := by simpa using hap 1
    set s₁ : (discreteTowerRaw hm).alg 1 := ⟨s, algOneDenseSubalg_le_alg_one hm hs⟩
    have hEsub : (E₀ a).1 - (E₀ s₁).1 = (E₀ (a - s₁)).1 := by
      change (tracialCondExp hΩ hle0 ⟨a.1, hle1 a.2⟩ - tracialCondExp hΩ hle0 ⟨s, hle1 s₁.2⟩).1 = _
      rw [← map_sub]; rfl
    have hdiff_eq : (e₂ * a.1 * e₂) Ω - ((E₀ a).1 * e₂) Ω =
        e₂ (a.1 (e₂ Ω) - s (e₂ Ω)) - e₂ ((E₀ (a - s₁)).1 Ω) := by
      have hhs := congrArg (· Ω) (discreteTowerRaw_hcov_dense hm hs)
      have hcm := congrArg (· Ω) (hcomm0 (E₀ (a - s₁)).1 (E₀ (a - s₁)).2)
      calc (e₂ * a.1 * e₂) Ω - ((E₀ a).1 * e₂) Ω
          = ((e₂ * a.1 * e₂) Ω - (e₂ * s * e₂) Ω) - (((E₀ a).1 * e₂) Ω - ((E₀ s₁).1 * e₂) Ω) := by
            rw [hhs]; abel
        _ = e₂ (a.1 (e₂ Ω) - s (e₂ Ω)) - (((E₀ a).1 - (E₀ s₁).1) * e₂) Ω := by
            rw [sub_mul, sub_apply]; congr 1
            change e₂ (a.1 (e₂ Ω)) - e₂ (s (e₂ Ω)) = _; rw [map_sub]
        _ = e₂ (a.1 (e₂ Ω) - s (e₂ Ω)) - e₂ ((E₀ (a - s₁)).1 Ω) := by rw [hEsub, hcm]; rfl
    have hE_norm : ‖(E₀ (a - s₁)).1 Ω‖ ≤ ‖a.1 Ω - s Ω‖ := by
      change ‖(tracialCondExp hΩ hle0 ⟨a.1 - s, hle1 (a - s₁).2⟩).1 Ω‖ ≤ _
      rw [tracialCondExp_apply_vec]; exact Submodule.norm_starProjection_apply_le _ _
    rw [dist_eq_norm, hdiff_eq]
    have hL := (e₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _))
    have hR := (e₂.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hE_norm.trans h0.le) (norm_nonneg _))
    have htri := norm_sub_le (e₂ (a.1 (e₂ Ω) - s (e₂ Ω))) (e₂ ((E₀ (a - s₁)).1 Ω))
    calc ‖e₂ (a.1 (e₂ Ω) - s (e₂ Ω)) - e₂ ((E₀ (a - s₁)).1 Ω)‖
        ≤ 2 * (‖e₂‖ + 1) * δ := by linarith
      _ = ε := by dsimp only [δ]; field_simp
  exact sub_eq_zero.mp (hΩ.isSeparatingVector
    (sub_mem (mul_mem (mul_mem (hle2 ((discreteTowerRaw hm).proj_mem_alg 0)) (hle1 a.2))
      (hle2 ((discreteTowerRaw hm).proj_mem_alg 0)))
      (mul_mem (hle0 (E₀ a).2) (hle2 ((discreteTowerRaw hm).proj_mem_alg 0))))
    (by rw [sub_apply, hvec, sub_self]))
private lemma subfactorIndex_eq_of_starAlgEquiv_markov {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {A₁ A₂ : VonNeumannAlgebra H} {M₁ M₂ : VonNeumannAlgebra K} {Ω : H} {Ω₂ : K}
    (hLe₁₂ : A₁ ≤ A₂) (hLeM : M₁ ≤ M₂) (hΩ₂ : IsTracialCyclicVector M₂ Ω₂)
    {D₁ : A₁ → ℝ≥0∞} {D₂ : A₂ → ℝ≥0∞} {DM₁ : M₁ → ℝ≥0∞} {DM₂ : M₂ → ℝ≥0∞}
    (hD₁ : StarProjection.IsTypeII1Factor A₁ D₁) (hD₂ : StarProjection.IsTypeII1Factor A₂ D₂)
    (hDM₁ : StarProjection.IsTypeII1Factor M₁ DM₁) (hDM₂ : StarProjection.IsTypeII1Factor M₂ DM₂)
    (Φ : A₂ ≃⋆ₐ[ℂ] M₂) (hΦ_mem : ∀ x : A₂, (Φ x).1 ∈ M₁ ↔ x.1 ∈ A₁)
    (hΦ_norm : ∀ x : A₂, ‖(Φ x).1‖ ≤ ‖x.1‖)
    (htr : ∀ y : A₂, vectorTrace M₂ Ω₂ (Φ y) = ⟪Ω, y.1 Ω⟫_ℂ)
    (e₁_raw : A₂) (he₁_raw : IsStarProjection e₁_raw) (he₁_raw_ne : e₁_raw ≠ 0)
    (β : ℝ) (hβ : 0 < β) (hgen_raw : adjoin ((A₁ : Set _) ∪ {e₁_raw.1}) = A₂)
    (hmarkov_raw : ∀ a : A₁, ⟪Ω, (a.1 * e₁_raw.1) Ω⟫_ℂ = (β : ℂ)⁻¹ * ⟪Ω, a.1 Ω⟫_ℂ)
    (hcov_raw : ∀ a : A₁, ∃ ea : A₁, e₁_raw * inclusion hLe₁₂ a * e₁_raw =
      inclusion hLe₁₂ ea * e₁_raw ∧ inclusion hLe₁₂ ea * e₁_raw = e₁_raw * inclusion hLe₁₂ ea)
    (htr_e₁ : ⟪Ω, e₁_raw.1 Ω⟫_ℂ = (β : ℂ)⁻¹) :
    subfactorIndex A₁ A₂ = ENNReal.ofReal β := by
  let e₁ : M₂ := Φ e₁_raw
  have he₁ : IsStarProjection e₁ :=
    ⟨by change Φ e₁_raw * Φ e₁_raw = Φ e₁_raw; rw [← map_mul, he₁_raw.1.eq],
     (map_star Φ.toStarAlgHom e₁_raw).symm.trans (congrArg Φ he₁_raw.2.star_eq)⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₁_raw_ne (Φ.injective (h0.trans (map_zero Φ).symm))
  have hgen : adjoin ((M₁ : Set _) ∪ {e₁.1}) = M₂ :=
    adjoin_image_eq_of_normal (Set.union_subset hLe₁₂ (Set.singleton_subset_iff.mpr e₁_raw.2))
      hgen_raw hΩ₂ Φ.toStarAlgHom Φ.surjective hΦ_norm
      (fun ε hε ↦ ⟨1, ![Ω], fun x ↦ by
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; change ‖vectorTrace M₂ Ω₂ (Φ x) - _‖ ≤ _
        rw [htr x, sub_self, norm_zero]; positivity⟩)
      (adjoin_le_iff.mpr (Set.union_subset hLeM (Set.singleton_subset_iff.mpr e₁.2)))
      (by rintro x (hx | rfl); · exact subset_adjoin _ (Or.inl ((hΦ_mem ⟨x, hLe₁₂ hx⟩).mpr hx))
          · exact subset_adjoin _ (Or.inr rfl))
  have hpull : ∀ a : M₁, ∃ a₁ : A₁, Φ (inclusion hLe₁₂ a₁) = inclusion hLeM a := fun a ↦ by
    let y : A₂ := Φ.symm (inclusion hLeM a)
    exact ⟨⟨y.1, (hΦ_mem y).mp (by simp [y])⟩, by change Φ y = _; simp [y]⟩
  have hmarkov : ∀ a : M₁, vectorTrace M₂ Ω₂ (inclusion hLeM a * e₁) =
      (β : ℂ)⁻¹ * vectorTrace M₂ Ω₂ (inclusion hLeM a) := fun a ↦ by
    obtain ⟨a₁, ha₁⟩ := hpull a
    rw [← ha₁, show Φ (inclusion hLe₁₂ a₁) * e₁ = Φ (inclusion hLe₁₂ a₁ * e₁_raw) from
      (map_mul Φ _ _).symm, htr, htr]; exact hmarkov_raw a₁
  have hcov : ∀ a : M₁, ∃ ea : M₁, e₁ * inclusion hLeM a * e₁ = inclusion hLeM ea * e₁ ∧
      inclusion hLeM ea * e₁ = e₁ * inclusion hLeM ea := fun a ↦ by
    obtain ⟨a₁, ha₁⟩ := hpull a; obtain ⟨ea₁, h1, h2⟩ := hcov_raw a₁
    refine ⟨⟨(Φ (inclusion hLe₁₂ ea₁)).1, (hΦ_mem (inclusion hLe₁₂ ea₁)).mpr ea₁.2⟩, ?_, ?_⟩
    · rw [← ha₁]; change Φ e₁_raw * Φ (inclusion hLe₁₂ a₁) * Φ e₁_raw =
        Φ (inclusion hLe₁₂ ea₁) * Φ e₁_raw
      rw [← map_mul, ← map_mul, ← map_mul]; exact congrArg Φ h1
    · change Φ (inclusion hLe₁₂ ea₁) * Φ e₁_raw = Φ e₁_raw * Φ (inclusion hLe₁₂ ea₁)
      rw [← map_mul, ← map_mul]; exact congrArg Φ h2
  obtain ⟨-, -, -, heqv, hfin⟩ :=
    nextBasicConstruction_of_markov hΩ₂ hLeM hDM₁ hDM₂ e₁ he₁ he₁_ne β hβ hgen hmarkov hcov
  obtain ⟨D₃, hT₃⟩ := exists_isTypeII1Factor_basicConstructionVNA hΩ₂ hLeM hDM₁ hDM₂ hfin
  obtain ⟨τ₃, hτ₃_tr, hτ₃_faith, _, _⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT₃
  rw [subfactorIndex_eq_of_starAlgEquiv hLe₁₂ hLeM hD₁ hD₂ hDM₁ hDM₂ Φ hΦ_mem,
    subfactorIndex_eq_of_isProjectionFinite hΩ₂ hLeM hDM₁ hDM₂ hfin hτ₃_tr,
    ← positiveLinearMap_re_eq_of_murrayVonNeumannEquiv hτ₃_tr heqv,
    (markovTrace_basicConstructionVNA hΩ₂ hLeM hDM₁ hDM₂ hτ₃_tr hτ₃_faith).2.2.1 e₁,
    htr e₁_raw, htr_e₁]
  have hre : ((β : ℂ)⁻¹).re = β⁻¹ := by
    simp only [Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal]; field_simp [hβ.ne']
  rw [hre, inv_inv]
private lemma subfactorIndex_eq_of_markov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A₁ A₂ : VonNeumannAlgebra H} {Ω : H}
    (hLe₁₂ : A₁ ≤ A₂) {D₁ : A₁ → ℝ≥0∞} {D₂ : A₂ → ℝ≥0∞}
    (hD₁ : StarProjection.IsTypeII1Factor A₁ D₁) (hD₂ : StarProjection.IsTypeII1Factor A₂ D₂)
    (hvec₂ : (A₂.vectorTrace Ω).IsTracialState)
    (e₁_raw : A₂) (he₁_raw : IsStarProjection e₁_raw) (he₁_raw_ne : e₁_raw ≠ 0)
    (β : ℝ) (hβ : 0 < β) (hgen_raw : adjoin ((A₁ : Set _) ∪ {e₁_raw.1}) = A₂)
    (hmarkov_raw : ∀ a : A₁, ⟪Ω, (a.1 * e₁_raw.1) Ω⟫_ℂ = (β : ℂ)⁻¹ * ⟪Ω, a.1 Ω⟫_ℂ)
    (hcov_raw : ∀ a : A₁, ∃ ea : A₁, e₁_raw * inclusion hLe₁₂ a * e₁_raw =
      inclusion hLe₁₂ ea * e₁_raw ∧ inclusion hLe₁₂ ea * e₁_raw = e₁_raw * inclusion hLe₁₂ ea)
    (htr_e₁ : ⟪Ω, e₁_raw.1 Ω⟫_ℂ = (β : ℂ)⁻¹) : subfactorIndex A₁ A₂ = ENNReal.ofReal β := by
  obtain ⟨τ₂, hτ₂_tr, hτ₂_faith, _, hτ₂_approx⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hD₂
  have hτ₂_eq : τ₂ = A₂.vectorTrace Ω := eq_of_isTracialState_of_isTypeII1Factor hD₂ hτ₂_tr hvec₂
  exact subfactorIndex_eq_of_starAlgEquiv_markov hLe₁₂
    (gnsSubfactorVNA_le hLe₁₂ hτ₂_tr hτ₂_faith hτ₂_approx)
    (isTracialCyclicVector_gnsVector hτ₂_tr hτ₂_faith hτ₂_approx) hD₁ hD₂
    (isTypeII1Factor_of_starAlgEquiv
      (gnsSubfactorStarAlgEquiv hLe₁₂ hτ₂_tr hτ₂_faith hτ₂_approx) hD₁)
    (isTypeII1Factor_of_starAlgEquiv (gnsStarAlgEquiv hτ₂_faith hτ₂_approx) hD₂)
    (gnsStarAlgEquiv hτ₂_faith hτ₂_approx)
    (fun x ↦ mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff hLe₁₂ hτ₂_tr hτ₂_faith hτ₂_approx x)
    (fun y ↦ by change ‖(gnsStarAlgEquiv hτ₂_faith hτ₂_approx y).1‖ ≤ ‖y.1‖
                rw [gnsStarAlgEquiv_apply, norm_gnsStarAlgHom hτ₂_faith]; rfl)
    (fun y ↦ by rw [vectorTrace_apply, gnsStarAlgEquiv_apply, gnsStarAlgHom_apply_gnsVector,
      PositiveLinearMap.toGNS_apply, τ₂.inner_gnsVector_coe, hτ₂_eq, vectorTrace_apply])
    e₁_raw he₁_raw he₁_raw_ne β hβ hgen_raw hmarkov_raw hcov_raw htr_e₁
private lemma subfactorIndex_discreteTowerRaw {m : ℕ} (hm : 3 ≤ m) (hm4 : 4 ≤ m) :
    subfactorIndex ((discreteTowerRaw hm).alg 0) ((discreteTowerRaw hm).alg 1) =
      ENNReal.ofReal (pathIndexParam m) := by
  let Ushift := gnsShiftUnitary hm
  have h0_ii1 : ∃ D, StarProjection.IsTypeII1Factor ((discreteTowerRaw hm).alg 0) D :=
    (discreteTowerRaw_alg_zero_eq_oneSided hm).symm ▸ exists_isTypeII1Factor_oneSidedAlg hm hm4
  obtain ⟨D₁, hD₁⟩ : ∃ D, StarProjection.IsTypeII1Factor ((discreteTowerRaw hm).alg 1) D := by
    rw [← exists_isTypeII1Factor_mapLinearIsometryEquiv_iff Ushift,
      ← discreteTowerRaw_alg_eq_map_succ hm 0]; exact h0_ii1
  obtain ⟨D₂, hD₂⟩ : ∃ D, StarProjection.IsTypeII1Factor ((discreteTowerRaw hm).alg 2) D := by
    rw [← exists_isTypeII1Factor_mapLinearIsometryEquiv_iff Ushift,
      ← discreteTowerRaw_alg_eq_map_succ hm 1]; exact ⟨D₁, hD₁⟩
  rw [discreteTowerRaw_alg_eq_map_succ hm 0, discreteTowerRaw_alg_eq_map_succ hm 1,
    subfactorIndex_mapLinearIsometryEquiv, ← discreteTowerRaw_alg_eq_map_succ hm 1]
  have hΩ := isTracialCyclicVector_biInfTotalAlg hm
  have hle2 := discreteTowerRaw_alg_le_biInfTotalAlg hm 2
  have hLe₁₂ : (discreteTowerRaw hm).alg 1 ≤ (discreteTowerRaw hm).alg 2 :=
    (discreteTowerRaw hm).alg_mono (by omega)
  have hproj0 : (discreteTowerRaw hm).proj 0 = biInfRep hm (spX (-2)) := by
    change biInfRep hm (spX (-(0 : ℤ) - 2)) = _; norm_num
  let e₁_raw : (discreteTowerRaw hm).alg 2 :=
    ⟨(discreteTowerRaw hm).proj 0, (discreteTowerRaw hm).proj_mem_alg 0⟩
  exact subfactorIndex_eq_of_markov (Ω := biInfΩ hm) hLe₁₂ hD₁ hD₂
    ⟨by simpa [vectorTrace_apply] using hΩ.isTracialState_vectorTrace.1,
     fun x y ↦ by simpa [vectorTrace_apply] using hΩ.tracial ⟨x.1, hle2 x.2⟩ ⟨y.1, hle2 y.2⟩⟩
    e₁_raw ⟨Subtype.ext ((discreteTowerRaw hm).isStarProjection_proj 0).1.eq,
      Subtype.ext ((discreteTowerRaw hm).isStarProjection_proj 0).2.star_eq⟩
    (fun h0 ↦ biInfRep_spX_ne_zero hm (-2) (hproj0.symm.trans (congrArg Subtype.val h0)))
    (pathIndexParam m) (pathIndexParam_pos hm)
    (le_antisymm
      (adjoin_le_iff.mpr (Set.union_subset hLe₁₂ (Set.singleton_subset_iff.mpr e₁_raw.2)))
      (adjoin_le_iff.mpr <| by
        rintro _ ⟨z, hz, rfl⟩; by_cases hz2 : z = -2
        · subst hz2; exact subset_adjoin _ (Or.inr hproj0.symm)
        · exact subset_adjoin _ (Or.inl (subset_adjoin _ ⟨z, by omega, rfl⟩))))
    (fun a ↦ by change ⟪biInfΩ hm, (a.1 * (discreteTowerRaw hm).proj 0) (biInfΩ hm)⟫_ℂ = _
                rw [hproj0]; exact discreteTowerRaw_hmarkov hm a.2)
    (fun a ↦ by
      obtain ⟨ea₀, hea₀⟩ := discreteTowerRaw_hcov hm a
      exact ⟨⟨ea₀.1, (discreteTowerRaw hm).alg_mono (by omega) ea₀.2⟩,
        Subtype.ext (by change (discreteTowerRaw hm).proj 0 * a.1 * (discreteTowerRaw hm).proj 0 =
          ea₀.1 * (discreteTowerRaw hm).proj 0; rw [hproj0]; exact hea₀),
        Subtype.ext (mem_commutant_iff.mp ((discreteTowerRaw hm).proj_mem_commutant 0)
          ea₀.1 ea₀.2)⟩)
    (by change ⟪biInfΩ hm, (discreteTowerRaw hm).proj 0 (biInfΩ hm)⟫_ℂ = _
        rw [hproj0, biInfRep_inner_cyclic, biInfTrace_spX])

/-- For every integer `m ≥ 4`, the bi-infinite Temperley–Lieb GNS construction produces a
separable infinite-dimensional complex Hilbert space `H` and a concrete
`JonesSubfactorTower H (4 * Real.cos (Real.pi / m) ^ 2)` whose level-`0` and level-`1`
algebras are approximately finite-dimensional Type $\mathrm{II}_1$ factors with non-vanishing
Jones projections and genuine subfactor index $[A_1 : A_0] = 4\cos^2(\pi/m)$. -/
theorem exists_biInfiniteTL_jonesSubfactorTower {m : ℕ} (hm4 : 4 ≤ m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (_ : ¬ FiniteDimensional ℂ H)
      (T : JonesSubfactorTower H (4 * Real.cos (Real.pi / m) ^ 2))
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) =
        ENNReal.ofReal (4 * Real.cos (Real.pi / m) ^ 2) := by
  have hm : 3 ≤ m := by omega
  have hsep : TopologicalSpace.SeparableSpace (BiInfH hm) := separableSpace_biInfGNS hm
  have hinfH : ¬ FiniteDimensional ℂ (biInfTrace hm).HilbertGNS := fun hfin ↦
    not_finiteDimensional_oneSidedAlg hm hm4 (FiniteDimensional.of_injective
      (oneSidedAlg hm).toSubalgebra.val.toLinearMap Subtype.val_injective)
  let Ushift := gnsShiftUnitary hm
  have h0_ii1 : ∃ D, StarProjection.IsTypeII1Factor ((discreteTowerRaw hm).alg 0) D :=
    (discreteTowerRaw_alg_zero_eq_oneSided hm).symm ▸ exists_isTypeII1Factor_oneSidedAlg hm hm4
  have h1_ii1 : ∃ D, StarProjection.IsTypeII1Factor ((discreteTowerRaw hm).alg 1) D := by
    rw [← exists_isTypeII1Factor_mapLinearIsometryEquiv_iff Ushift,
      ← discreteTowerRaw_alg_eq_map_succ hm 0]; exact h0_ii1
  have h1_afd : ((discreteTowerRaw hm).alg 1).IsAFD := by
    rw [← show ((discreteTowerRaw hm).alg 0).mapLinearIsometryEquiv Ushift.symm =
        (discreteTowerRaw hm).alg 1 by
      rw [discreteTowerRaw_alg_eq_map_succ hm 0]; ext T; dsimp only [Ushift]; simp,
      discreteTowerRaw_alg_zero_eq_oneSided hm]
    exact (isAFD_oneSidedAlg hm).mapLinearIsometryEquiv Ushift.symm
  obtain ⟨D₀, hD₀⟩ := h0_ii1
  obtain ⟨D₁, hD₁⟩ := h1_ii1
  rw [← pathIndexParam_def m]
  exact ⟨BiInfH hm, inferInstance, inferInstance, inferInstance, hsep, hinfH,
    discreteTowerRaw hm, D₀, D₁, h1_afd, hD₀, hD₁,
    fun i ↦ biInfRep_spX_ne_zero hm _, subfactorIndex_discreteTowerRaw hm hm4⟩

end DiscreteConstruction
end PaperLib.VonNeumannAlgebra
