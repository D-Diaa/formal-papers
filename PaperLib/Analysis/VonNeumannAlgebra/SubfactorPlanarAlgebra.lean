module

public import PaperLib.Analysis.OperatorAlgebraClassification.InjectiveFactors
public import PaperLib.Analysis.VonNeumannAlgebra.PimsnerPopa
public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorLattice
public import TauCeti.Algebra.TemperleyLieb.Basic

import PaperLib.Algebra.TemperleyLieb.DiagramBasis
import PaperLib.Analysis.OperatorAlgebraClassification.ConnesHaagerup
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
import PaperLib.Analysis.VonNeumannAlgebra.PropertyGamma
import TauCeti.Analysis.VonNeumannAlgebra.Density
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subfactor Towers, Relative Commutant Planar Algebras, and Popa Reconstruction

Strong-operator bicommutant equivalence, basic and double Jones constructions (including sharp
commutant and two-sided span theorems together with explicit counterexamples refuting intersection
and single-element span variants), Temperley–Lieb loop-parameter scaling ($\delta = \sqrt{N}$ vs.
$\delta = N$), higher relative commutant towers $P_k = A_0' \cap A_k$, and von Neumann / Connes
classification pillars:

1. **Strong-operator bicommutant equivalence (`mem_bicommutant_iff_strong_approx`)**:
   - An operator $T \in \mathcal{B}(H)$ lies in the bicommutant $S''$ of a unital $*$-subalgebra
     $S \subseteq \mathcal{B}(H)$ iff $T$ is in the strong-operator closure of $S$.
2. **Basic construction commutant recovery, double basic construction, and sharpness**:
   - Repaired commutant recovery `commutant_eq_sup_adjoin_of_eq_inf_commutant`
     ($A_0' = A_1' \sqcup \mathrm{adjoin}\{e\}$) and explicit counterexample on $\mathbb{C}^2$
     `exists_fin_two_adjoin_inter_jonesProj_ne_commutant` refuting $A_0' = (A_1' \cap \{e\})''$.
   - Explicit counterexample on $M_3(\mathbb{C})$ acting on $\mathbb{C}^9$
     `exists_matrix_three_basicConstruction_oneSidedSpan_ne_top` refuting
     $A_2 = \overline{A_1 + A_1 e b}$ for any single element $b \in A_1$.
   - Double basic construction Jones identities `double_basicConstruction_jones_relations`
     ($F \circ L_e \circ F = \beta^{-1} F$ and $L_e \circ F \circ L_e = \beta^{-1} L_e$ on
     $\mathrm{basicConstructionSpan}(A_1, e)$).
   - Temperley–Lieb loop-parameter scaling `temperleyLieb_sqrt_scaling_relations`
     ($\delta = \sqrt{N}$) and disproof `temperleyLieb_linear_loop_ne_inv_mul` ($\delta = N > 1$).
3. **Iterated Jones towers, higher relative commutants, and classification pillars**:
   - `JonesSubfactorTower`, `higherRelCommutant`, Temperley–Lieb generator inclusions
     `jonesProj_mem_higherRelCommutant`, and intermediate projection inclusions
     `intermediate_proj_mem_higherRelCommutant`.
   - Direct integral / abelian spectral generation and amenable ICC group hyperfiniteness
     classification pillars.

## Main declarations

* `PaperLib.VonNeumannAlgebra.mem_bicommutant_iff_strong_approx`
* `PaperLib.VonNeumannAlgebra.commutant_eq_sup_adjoin_of_eq_inf_commutant`,
  `PaperLib.VonNeumannAlgebra.exists_fin_two_adjoin_inter_jonesProj_ne_commutant`,
  `PaperLib.VonNeumannAlgebra.exists_matrix_three_basicConstruction_oneSidedSpan_ne_top`
* `PaperLib.StarSubalgebra.IsBasicConstruction.double_basicConstruction_jones_relations`
* `PaperLib.TemperleyLieb.temperleyLieb_sqrt_scaling_relations`,
  `PaperLib.TemperleyLieb.temperleyLieb_linear_loop_ne_inv_mul`
* `PaperLib.VonNeumannAlgebra.JonesSubfactorTower`,
  `PaperLib.VonNeumannAlgebra.higherRelCommutant`,
  `PaperLib.VonNeumannAlgebra.jonesProj_mem_higherRelCommutant`,
  `PaperLib.VonNeumannAlgebra.intermediate_proj_mem_higherRelCommutant`
* `PaperLib.VonNeumannAlgebra.vonNeumann_abelian_and_central_decomposition`,
  `PaperLib.VonNeumannAlgebra.connes_amenable_icc_groupVonNeumannAlgebra_hyperfinite`

## References

* J. von Neumann, *On rings of operators. Reduction theory*, Ann. of Math. **50** (1949), 401–485.
* A. Connes, *Classification of injective factors*, Ann. of Math. **104** (1976), 73–115.
* V. F. R. Jones, *Index for subfactors*, Invent. Math. **72** (1983), 1–25.
* V. F. R. Jones and V. S. Sunder, *Introduction to Subfactors*, Cambridge Univ. Press, 1997.
-/

public section

open scoped InnerProductSpace ENNReal Matrix Topology
open TauCeti TopologicalSpace VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

section BicommutantAndBasicSharpness

/-- **von Neumann's bicommutant theorem in strong-operator form**: for any unital $*$-subalgebra
`S` of bounded operators on a complex Hilbert space `H`, `T ∈ S''` **if and only if** `T` is
approximable on every finite tuple of vectors in `H` by elements of `S`. -/
theorem mem_bicommutant_iff_strong_approx.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    T ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer ↔
      ∀ (n : ℕ) (v : Fin n → H) {ε : ℝ}, 0 < ε →
        ∃ s ∈ S, ∀ i : Fin n, ‖T (v i) - s (v i)‖ < ε := by
  constructor
  · intro hT n v ε hε
    exact StarSubalgebra.exists_forall_norm_sub_apply_lt_of_mem_centralizer_centralizer S hT v hε
  · intro happrox R hR
    rw [Set.mem_centralizer_iff] at hR
    ext w
    change R (T w) = T (R w)
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := ε / (‖R‖ + 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨s, hs, hsw⟩ := happrox 2 ![w, R w] hδ
    have hw0 : ‖T w - s w‖ < δ := hsw 0
    have hw1 : ‖T (R w) - s (R w)‖ < δ := hsw 1
    have hcomm : R (s w) = s (R w) := by
      simpa using DFunLike.congr_fun (hR s hs).symm w
    calc ‖R (T w) - T (R w)‖
      = ‖R (T w - s w) - (T (R w) - s (R w))‖ := by rw [map_sub, hcomm]; abel_nf
    _ ≤ ‖R (T w - s w)‖ + ‖T (R w) - s (R w)‖ := norm_sub_le _ _
    _ ≤ ‖R‖ * ‖T w - s w‖ + ‖T (R w) - s (R w)‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm R _
    _ ≤ ‖R‖ * δ + δ := by gcongr
    _ = (‖R‖ + 1) * (ε / (‖R‖ + 2)) := by dsimp only [δ]; ring
    _ ≤ ε := by
        have hpos : (0 : ℝ) < ‖R‖ + 2 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hpos]
        nlinarith [norm_nonneg R]

/-- **Sharp commutant recovery from the Jones projection**: if $A_0 = A_1 \sqcap
(\mathrm{adjoin}\{e\})'$, then $A_0' = A_1' \sqcup \mathrm{adjoin}\{e\} = (A_1' \cup \{e\})''$. -/
theorem commutant_eq_sup_adjoin_of_eq_inf_commutant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A₀ A₁ : VonNeumannAlgebra H} {e : H →L[ℂ] H}
    (hA₀ : A₀ = A₁ ⊓ (adjoin ({e} : Set (H →L[ℂ] H))).commutant) :
    A₀.commutant = A₁.commutant ⊔ adjoin ({e} : Set (H →L[ℂ] H)) ∧
      A₀.commutant = adjoin ((A₁.commutant : Set (H →L[ℂ] H)) ∪ {e}) := by
  have h1 : A₀.commutant = A₁.commutant ⊔ adjoin ({e} : Set (H →L[ℂ] H)) := by
    rw [hA₀, commutant_inf, commutant_commutant]
  refine ⟨h1, h1.trans ?_⟩
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact fun x hx ↦ subset_adjoin ((A₁.commutant : Set (H →L[ℂ] H)) ∪ {e}) (Or.inl hx)
    · exact adjoin_mono Set.subset_union_right
  · refine adjoin_le_iff.mpr ?_
    rintro x (hx | hx)
    · exact (le_sup_left : A₁.commutant ≤ _) hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (le_sup_right : adjoin ({e} : Set (H →L[ℂ] H)) ≤ _)
        (subset_adjoin ({e} : Set (H →L[ℂ] H)) rfl)

/-- **Disproof of the intersection commutant formula $A_0' = (A_1' \cap \{e\})''$**: on
$H = \mathbb{C}^2$, for $A_0 = \bot \subsetneq A_1 = D_2(\mathbb{C})$ and the genuine Jones
projection $e = \frac{1}{2}\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$, one
has $A_0 = A_1 \sqcap (\mathrm{adjoin}\{e\})'$, yet $(A_1' \cap \{e\})'' = \bot \ne \top = A_0'$. -/
theorem exists_fin_two_adjoin_inter_jonesProj_ne_commutant :
    ∃ (A₀ A₁ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      (e : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      A₀ < A₁ ∧ IsStarProjection e ∧
      A₀ = A₁ ⊓ (adjoin ({e} : Set _)).commutant ∧
      adjoin ((A₁.commutant : Set _) ∩ {e}) ≠ A₀.commutant := by
  let mkLin (M : Matrix (Fin 2) (Fin 2) ℂ) :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ M i 0 * v 0 + M i 1 * v 1
      map_add' := fun v w ↦ by
        ext i; simp only [PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  let mk (M : Matrix (Fin 2) (Fin 2) ℂ) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (mkLin M).toContinuousLinearMap
  let basisVec (a : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 fun b ↦ if b = a then 1 else 0
  have hmk_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
      mk M v i = M i 0 * v 0 + M i 1 * v 1 := rfl
  have hbasis_apply (a b : Fin 2) :
      basisVec a b = if b = a then 1 else 0 := rfl
  have hvec_decomp (v : EuclideanSpace ℂ (Fin 2)) :
      v = v 0 • basisVec 0 + v 1 • basisVec 1 := by
    ext i; fin_cases i <;> simp [hbasis_apply]
  have hmk_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : mk (M * N) = mk M * mk N := by
    ext v i
    change mk (M * N) v i = mk M (mk N v) i
    rw [hmk_apply, hmk_apply, hmk_apply, hmk_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hmk_star (M : Matrix (Fin 2) (Fin 2) ℂ) : mk Mᴴ = star (mk M) := by
    ext1 v; apply ext_inner_right ℂ; intro w
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hmk_apply, hmk_apply, hmk_apply, hmk_apply]
    simp only [RCLike.inner_apply, Matrix.conjTranspose_apply, starRingEnd_apply,
      star_add, star_mul, star_star]
    ring
  let P0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
  let d0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := mk P0
  let e : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := mk J
  let A₀ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊥
  let A₁ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) :=
    adjoin ({d0} : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
  have hd0_mem : d0 ∈ A₁ :=
    subset_adjoin ({d0} : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) rfl
  have hd0_not_bot : d0 ∉ A₀ := by
    rw [mem_bot]
    rintro ⟨c, hc⟩
    have hv0 :=
      congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T (basisVec 0) 0)
        hc
    have hv1 :=
      congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T (basisVec 1) 1)
        hc
    change (c • basisVec 0) 0 = mk P0 (basisVec 0) 0 at hv0
    change (c • basisVec 1) 1 = mk P0 (basisVec 1) 1 at hv1
    rw [hmk_apply] at hv0
    rw [hmk_apply] at hv1
    have hL0 : (c • basisVec 0) 0 = c := by simp [hbasis_apply]
    have hL1 : (c • basisVec 1) 1 = c := by simp [hbasis_apply]
    have hR0 : P0 0 0 * basisVec 0 0 + P0 0 1 * basisVec 0 1 = 1 := by
      simp [P0, hbasis_apply]
    have hR1 : P0 1 0 * basisVec 1 0 + P0 1 1 * basisVec 1 1 = 0 := by
      simp [P0, hbasis_apply]
    rw [hL0, hR0] at hv0
    rw [hL1, hR1] at hv1
    exact one_ne_zero (hv0.symm.trans hv1)
  have hlt : A₀ < A₁ := lt_of_le_of_ne bot_le fun h ↦ hd0_not_bot (h ▸ hd0_mem)
  have he_proj : IsStarProjection e := by
    refine ⟨?_, ?_⟩
    · change mk J * mk J = mk J
      rw [← hmk_mul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [J, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    · change star (mk J) = mk J
      rw [← hmk_star]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hd0_comm_diag : ∀ T ∈ A₁,
      T (basisVec 0) 1 = 0 ∧ T (basisVec 1) 0 = 0 := by
    have hd0_self : d0 ∈ A₁.commutant := by
      have hsub : A₁ = adjoin ({d0} : Set _) := rfl
      rw [hsub, ← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]
      have hd0_sa : star d0 = d0 := by
        change star (mk P0) = mk P0
        rw [← hmk_star]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [P0]
      rintro y (rfl | hy)
      · rfl
      · rw [Set.mem_star, Set.mem_singleton_iff] at hy
        have hy' : y = d0 := by rw [← hd0_sa, ← hy, star_star]
        rw [hy']
    intro T hT
    have hcomm := mem_commutant_iff.mp hd0_self T hT
    have h0 :=
      congrArg (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S (basisVec 0) 1)
        hcomm
    have h1 :=
      congrArg (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S (basisVec 1) 0)
        hcomm
    have hp0_e0 : d0 (basisVec 0) = basisVec 0 := by
      ext i; rw [hmk_apply]; fin_cases i <;> simp [P0, hbasis_apply]
    have hp0_e1 : d0 (basisVec 1) = 0 := by
      ext i; rw [hmk_apply]; fin_cases i <;> simp [P0, hbasis_apply]
    change T (d0 (basisVec 0)) 1 = d0 (T (basisVec 0)) 1 at h0
    change T (d0 (basisVec 1)) 0 = d0 (T (basisVec 1)) 0 at h1
    rw [hp0_e0, hmk_apply] at h0
    rw [hp0_e1, map_zero, PiLp.zero_apply, hmk_apply] at h1
    have hP10 : P0 1 0 = 0 := rfl
    have hP11 : P0 1 1 = 0 := rfl
    have hP00 : P0 0 0 = 1 := rfl
    have hP01 : P0 0 1 = 0 := rfl
    rw [hP10, hP11, zero_mul, zero_mul, add_zero] at h0
    rw [hP00, hP01, one_mul, zero_mul, add_zero] at h1
    exact ⟨h0, h1.symm⟩
  have hrec : A₀ = A₁ ⊓ (adjoin ({e} : Set _)).commutant := by
    apply le_antisymm bot_le
    intro T hT
    rw [mem_inf] at hT
    obtain ⟨hTA₁, hTe⟩ := hT
    rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff] at hTe
    have hcomm_e : e * T = T * e := hTe e (Or.inl rfl)
    obtain ⟨h01, h10⟩ := hd0_comm_diag T hTA₁
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ T (basisVec j) i
    have hmkM : mk M = T := by
      ext v i
      conv_rhs => rw [hvec_decomp v]
      rw [map_add, map_smul, map_smul, hmk_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [M, Matrix.of_apply, smul_eq_mul]
      ring
    have hM01 : M 1 0 = 0 := h01
    have hM10 : M 0 1 = 0 := h10
    have hmk_inj : Function.Injective mk := by
      intro X Y hXY
      ext i j
      have hj :=
        congrArg
          (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S (basisVec j) i) hXY
      rw [hmk_apply, hmk_apply] at hj
      fin_cases j <;> simpa [hbasis_apply] using hj
    have hJM : J * M = M * J := hmk_inj (by rw [hmk_mul, hmk_mul, hmkM]; exact hcomm_e)
    have hdiag_eq : M 0 0 = M 1 1 := by
      have h01' := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) hJM
      have hJ00 : J 0 0 = 1 / 2 := rfl
      have hJ01 : J 0 1 = 1 / 2 := rfl
      have hJ11 : J 1 1 = 1 / 2 := rfl
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hJ00, hJ01, hJ11, hM10] at h01'
      linear_combination -2 * h01'
    rw [mem_bot]
    refine ⟨M 0 0, ?_⟩
    rw [← hmkM]
    ext v i
    change (M 0 0 • v) i = mk M v i
    rw [PiLp.smul_apply, smul_eq_mul, hmk_apply]
    fin_cases i
    · change M 0 0 * v 0 = M 0 0 * v 0 + M 0 1 * v 1
      rw [hM10, zero_mul, add_zero]
    · change M 0 0 * v 1 = M 1 0 * v 0 + M 1 1 * v 1
      rw [hM01, ← hdiag_eq, zero_mul, zero_add]
  have he_not_comm : e ∉ A₁.commutant := by
    intro hec
    have hc := mem_commutant_iff.mp hec d0 hd0_mem
    have hv :=
      congrArg (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S (basisVec 0) 1)
        hc
    change d0 (e (basisVec 0)) 1 = e (d0 (basisVec 0)) 1 at hv
    rw [hmk_apply, hmk_apply, hmk_apply, hmk_apply, hmk_apply, hmk_apply] at hv
    have hP10 : P0 1 0 = 0 := rfl
    have hP11 : P0 1 1 = 0 := rfl
    have hP00 : P0 0 0 = 1 := rfl
    have hP01 : P0 0 1 = 0 := rfl
    have hJ10 : J 1 0 = 1 / 2 := rfl
    have hJ11 : J 1 1 = 1 / 2 := rfl
    rw [hP10, hP11, hP00, hP01, hJ10, hJ11, hbasis_apply, hbasis_apply] at hv
    norm_num at hv
  have hinter_empty :
      (A₁.commutant : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∩ {e} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hx rfl
    exact he_not_comm hx
  refine ⟨A₀, A₁, e, hlt, he_proj, hrec, ?_⟩
  rw [hinter_empty]
  have hadj_empty :
      adjoin (∅ : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = ⊥ :=
    le_antisymm (adjoin_le_iff.mpr (Set.empty_subset _)) bot_le
  rw [hadj_empty]
  have hA0_comm : A₀.commutant = ⊤ := commutant_bot
  rw [hA0_comm]
  intro hbot_top
  apply hd0_not_bot
  change d0 ∈ (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
  rw [hbot_top]
  exact mem_top

/-- **Disproof of the single-element basic construction span formula $A_2 = \overline{A_1 +
A_1 e b}$**: on $H = \mathbb{C}^9 \cong L^2(M_3(\mathbb{C}))$, left multiplication by
$A_1 = M_3(\mathbb{C})$ over $A_0 = \bot$ with the normalized identity rank-$1$ Jones projection
$e$ generates $A_2 = \mathrm{adjoin}(A_1 \cup \{e\}) = \top$ ($\dim_{\mathbb{C}} = 81$), whereas
for EVERY single element $b \in A_1$, the topological closure of $\mathrm{span}_{\mathbb{C}}(A_1
\cup A_1 e b)$ is a proper subspace of $\mathcal{B}(H)$ of dimension at most $18 < 81$. -/
theorem exists_matrix_three_basicConstruction_oneSidedSpan_ne_top :
    ∃ (A₁ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 3 × Fin 3)))
      (e : EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)),
      IsStarProjection e ∧
      adjoin ((A₁ : Set _) ∪ {e}) = ⊤ ∧
      ∀ b ∈ A₁,
        closure (↑(Submodule.span ℂ ((A₁ : Set _) ∪ {a * e * b | a ∈ A₁})) :
          Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
            EuclideanSpace ℂ (Fin 3 × Fin 3))) ≠ Set.univ := by
  let toMat (v : EuclideanSpace ℂ (Fin 3 × Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ v (i, j)
  let ofMat (M : Matrix (Fin 3) (Fin 3) ℂ) : EuclideanSpace ℂ (Fin 3 × Fin 3) :=
    WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ M p.1 p.2
  have hofMat (M : Matrix (Fin 3) (Fin 3) ℂ) (p : Fin 3 × Fin 3) :
      ofMat M p = M p.1 p.2 := rfl
  have htoMat (v : EuclideanSpace ℂ (Fin 3 × Fin 3)) (i j : Fin 3) :
      toMat v i j = v (i, j) := rfl
  let leftMulLin (X : Matrix (Fin 3) (Fin 3) ℂ) :
      EuclideanSpace ℂ (Fin 3 × Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) :=
    { toFun := fun v ↦ ofMat (X * toMat v)
      map_add' := fun v w ↦ by
        ext p
        simp only [hofMat, PiLp.add_apply, Matrix.mul_apply, htoMat, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext p
        simp only [hofMat, PiLp.smul_apply, RingHom.id_apply, Matrix.mul_apply, htoMat,
          smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  let L (X : Matrix (Fin 3) (Fin 3) ℂ) :
      EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) :=
    (leftMulLin X).toContinuousLinearMap
  have hL_apply (X : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3 × Fin 3))
      (p : Fin 3 × Fin 3) : L X v p = (X * toMat v) p.1 p.2 := rfl
  have hL_add (X Y : Matrix (Fin 3) (Fin 3) ℂ) : L (X + Y) = L X + L Y := by
    ext v p
    simp only [add_apply, PiLp.add_apply, hL_apply, Matrix.add_mul, Matrix.add_apply]
  have hL_smul (c : ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ) : L (c • X) = c • L X := by
    ext v p
    simp only [smul_apply, PiLp.smul_apply, hL_apply, Matrix.smul_mul, Matrix.smul_apply]
  have hL_mul (X Y : Matrix (Fin 3) (Fin 3) ℂ) : L (X * Y) = L X * L Y := by
    ext v p
    change ((X * Y) * toMat v) p.1 p.2 = (X * (Y * toMat v)) p.1 p.2
    rw [Matrix.mul_assoc]
  have hL_one : L 1 = 1 := by
    ext v p
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ) * toMat v) p.1 p.2 = v p
    rw [Matrix.one_mul]
    rfl
  have hL_star (X : Matrix (Fin 3) (Fin 3) ℂ) : L Xᴴ = star (L X) := by
    ext1 v; apply ext_inner_right ℂ; intro w
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, hL_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, htoMat, star_sum, star_mul, star_star]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_))
    refine Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  let LHom : Matrix (Fin 3) (Fin 3) ℂ →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)) :=
    { toFun := L
      map_one' := hL_one
      map_mul' := hL_mul
      map_zero' := by
        ext v p
        change ((0 : Matrix (Fin 3) (Fin 3) ℂ) * toMat v) p.1 p.2 = 0
        rw [Matrix.zero_mul, Matrix.zero_apply]
      map_add' := hL_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, hL_smul, hL_one, Algebra.algebraMap_eq_smul_one]
      map_star' := hL_star }
  let ξ : EuclideanSpace ℂ (Fin 3 × Fin 3) :=
    ofMat (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  let Kξ : Submodule ℂ (EuclideanSpace ℂ (Fin 3 × Fin 3)) := ℂ ∙ ξ
  let e : EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) :=
    Kξ.starProjection
  have he_proj : IsStarProjection e := isStarProjection_starProjection
  let A₁ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 3 × Fin 3)) :=
    adjoin (LHom.range : Set _)
  have hcyclic : ∀ v : EuclideanSpace ℂ (Fin 3 × Fin 3),
      L (((Real.sqrt 3 : ℝ) : ℂ) • toMat v) ξ = v := by
    intro v; ext p
    have hne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    change ((((Real.sqrt 3 : ℝ) : ℂ) • toMat v) *
      (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ))) p.1 p.2 = v p
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, Matrix.mul_one]
    rfl
  have hadj_top :
      adjoin ((A₁ : Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
        EuclideanSpace ℂ (Fin 3 × Fin 3))) ∪ {e}) = ⊤ := by
    have hcomm_bot :
        (adjoin ((A₁ : Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
          EuclideanSpace ℂ (Fin 3 × Fin 3))) ∪ {e})).commutant ≤ ⊥ := by
      intro T hT
      rw [← SetLike.mem_coe, coe_commutant_adjoin] at hT
      have hTe : T * e = e * T :=
        (Set.mem_centralizer_iff.mp hT e (Or.inl (Or.inr rfl))).symm
      have hTe_ξ : T (e ξ) = e (T ξ) := DFunLike.congr_fun hTe ξ
      have he_ξ : e ξ = ξ :=
        Kξ.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self ξ)
      have he_Tξ_mem : e (T ξ) ∈ Kξ := Kξ.starProjection_apply_mem (T ξ)
      rw [Submodule.mem_span_singleton] at he_Tξ_mem
      obtain ⟨c, hc⟩ := he_Tξ_mem
      have hTξ : T ξ = c • ξ := by rw [← he_ξ, hTe_ξ, ← hc]; rw [he_ξ]
      rw [mem_bot]
      refine ⟨c, ?_⟩
      ext1 v
      have hLA₁ : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, L X ∈ A₁ :=
        fun X ↦ subset_adjoin _ ⟨X, rfl⟩
      have hTL : T * L (((Real.sqrt 3 : ℝ) : ℂ) • toMat v) =
          L (((Real.sqrt 3 : ℝ) : ℂ) • toMat v) * T :=
        (Set.mem_centralizer_iff.mp hT _ (Or.inl (Or.inl (hLA₁ _)))).symm
      have hv_eq := DFunLike.congr_fun hTL ξ
      change T (L (((Real.sqrt 3 : ℝ) : ℂ) • toMat v) ξ) =
        L (((Real.sqrt 3 : ℝ) : ℂ) • toMat v) (T ξ) at hv_eq
      rw [hcyclic v, hTξ, map_smul, hcyclic v] at hv_eq
      simpa [Algebra.algebraMap_eq_smul_one] using hv_eq.symm
    have htop_le := commutant_le_commutant hcomm_bot
    rw [commutant_bot, commutant_commutant] at htop_le
    exact eq_top_iff.mpr htop_le
  have hA₁_eq_range :
      (A₁ : Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3))) =
        (LHom.range : Set _) := by
    apply Set.Subset.antisymm _ (subset_adjoin _)
    intro T hT
    have hbicomm :
        T ∈ (LHom.range : Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
          EuclideanSpace ℂ (Fin 3 × Fin 3))).centralizer.centralizer := by
      change T ∈
        (adjoin (LHom.range : Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
          EuclideanSpace ℂ (Fin 3 × Fin 3))) : Set _) at hT
      rwa [coe_adjoin_starSubalgebra LHom.range] at hT
    let Rlin (Y : Matrix (Fin 3) (Fin 3) ℂ) :
        EuclideanSpace ℂ (Fin 3 × Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) :=
      { toFun := fun v ↦ ofMat (toMat v * Y)
        map_add' := fun v w ↦ by
          ext p
          simp only [hofMat, PiLp.add_apply, Matrix.mul_apply, htoMat, add_mul,
            Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext p
          simp only [hofMat, PiLp.smul_apply, RingHom.id_apply, Matrix.mul_apply, htoMat,
            smul_eq_mul, mul_assoc, Finset.mul_sum] }
    let R (Y : Matrix (Fin 3) (Fin 3) ℂ) :
        EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) :=
      (Rlin Y).toContinuousLinearMap
    have hR_comm : ∀ Y : Matrix (Fin 3) (Fin 3) ℂ,
        R Y ∈ (LHom.range : Set _).centralizer := by
      intro Y S hS
      obtain ⟨X, hX⟩ := hS
      have hLX : L X = S := hX
      rw [← hLX]
      ext v p
      change (X * (toMat v * Y)) p.1 p.2 = ((X * toMat v) * Y) p.1 p.2
      rw [Matrix.mul_assoc]
    refine ⟨toMat (T (ofMat 1)), ?_⟩
    ext v p
    have hTR := DFunLike.congr_fun (hbicomm (R (toMat v)) (hR_comm (toMat v))) (ofMat 1)
    have hR1 : R (toMat v) (ofMat 1) = v := by
      ext q; change (toMat (ofMat 1) * toMat v) q.1 q.2 = v q
      have h1 : toMat (ofMat 1) = 1 := by ext i j; rfl
      rw [h1, Matrix.one_mul]; rfl
    change (toMat (T (ofMat 1)) * toMat v) p.1 p.2 = T v p
    have hp := congrArg (fun u : EuclideanSpace ℂ (Fin 3 × Fin 3) ↦ u p) hTR
    change (R (toMat v) (T (ofMat 1))) p = T (R (toMat v) (ofMat 1)) p at hp
    rw [hR1] at hp
    exact hp
  refine ⟨A₁, e, he_proj, hadj_top, fun b _ ↦ ?_⟩
  let fL : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)) :=
    LHom.toAlgHom.toLinearMap
  let fR : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)) :=
    { toFun := fun X ↦ L X * e * b
      map_add' := fun X Y ↦ by rw [hL_add, add_mul, add_mul]
      map_smul' := fun c X ↦ by rw [RingHom.id_apply, hL_smul, smul_mul_assoc, smul_mul_assoc] }
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
      EuclideanSpace ℂ (Fin 3 × Fin 3)) :=
    Submodule.span ℂ ((A₁ : Set _) ∪ {a * e * b | a ∈ A₁})
  have hW_le : W ≤ LinearMap.range fL ⊔ LinearMap.range fR := by
    refine Submodule.span_le.mpr ?_
    rintro y (hyA | ⟨a, haA, rfl⟩)
    · rw [hA₁_eq_range] at hyA
      obtain ⟨X, hX⟩ := hyA
      exact Submodule.mem_sup_left ⟨X, hX⟩
    · rw [← SetLike.mem_coe, hA₁_eq_range] at haA
      obtain ⟨X, hX⟩ := haA
      have hLX : L X = a := hX
      rw [← hLX]
      exact Submodule.mem_sup_right ⟨X, rfl⟩
  have hfin_mat : Module.finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  have hfin_W : Module.finrank ℂ W ≤ 18 := by
    have hmono := Submodule.finrank_mono hW_le
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fL) (LinearMap.range fR)
    have hrL := LinearMap.finrank_range_le fL
    have hrR := LinearMap.finrank_range_le fR
    omega
  have hfin_all :
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
        EuclideanSpace ℂ (Fin 3 × Fin 3)) = 81 := by
    let eqv : (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)) ≃ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 3 × Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3)) :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eqv.finrank_eq, Module.finrank_linearMap, finrank_euclideanSpace, Fintype.card_prod,
      Fintype.card_fin]
  have hW_closed :
      IsClosed (W : Set (EuclideanSpace ℂ (Fin 3 × Fin 3) →L[ℂ]
        EuclideanSpace ℂ (Fin 3 × Fin 3))) :=
    W.isClosed_of_finiteDimensional
  intro htop_cl
  rw [hW_closed.closure_eq] at htop_cl
  have hW_top : W = ⊤ := SetLike.ext' htop_cl
  rw [hW_top, finrank_top, hfin_all] at hfin_W
  omega

end BicommutantAndBasicSharpness

end PaperLib.VonNeumannAlgebra

namespace PaperLib.StarSubalgebra.IsBasicConstruction

/-- **Double basic construction Jones relations** ($f e f = \beta^{-1} f$ and $e f e =
\beta^{-1} e$): let `A₀.IsBasicConstruction A₁ E₁ e` inside `A₂` with left-multiplication operator
`L_e(w) = e * w` and an `A₁`-bimodule expectation operator `F : A₂ →ₗ[ℂ] A₂` (`∀ w, F w ∈ A₁`,
`F e = (β : ℂ)⁻¹ • 1`). Then `F ∘ₗ L_e ∘ₗ F = (β : ℂ)⁻¹ • F` on all of `A₂`, and
`L_e ∘ₗ F ∘ₗ L_e = (β : ℂ)⁻¹ • L_e` on the entire two-sided basic construction subspace
`A₁ + span(A₁ e A₁)` (`A₁.toSubalgebra.toSubmodule ⊔ A₁.basicConstructionSpan e`). -/
theorem double_basicConstruction_jones_relations
    {A₂ : Type*} [Ring A₂] [StarRing A₂] [Algebra ℂ A₂] [StarModule ℂ A₂]
    {A₀ A₁ : StarSubalgebra ℂ A₂} {E₁ : A₁ →ₗ[ℂ] A₁} {e : A₂}
    (hbc₁ : A₀.IsBasicConstruction A₁ E₁ e)
    (F : A₂ →ₗ[ℂ] A₂)
    (hF_mem : ∀ w : A₂, F w ∈ A₁)
    (hF_left : ∀ a ∈ A₁, ∀ w : A₂, F (a * w) = a * F w)
    (hF_right : ∀ w : A₂, ∀ b ∈ A₁, F (w * b) = F w * b)
    {β : ℝ} (hFe : F e = (β : ℂ)⁻¹ • 1) :
    let L_e : A₂ →ₗ[ℂ] A₂ := LinearMap.mulLeft ℂ e
    (∀ w : A₂, F (L_e (F w)) = (β : ℂ)⁻¹ • F w) ∧
      (∀ w ∈ A₁.toSubalgebra.toSubmodule ⊔ A₁.basicConstructionSpan e,
        L_e (F (L_e w)) = (β : ℂ)⁻¹ • L_e w) := by
  intro L_e
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · change F (e * F w) = (β : ℂ)⁻¹ • F w
    rw [hF_right e (F w) (hF_mem w), hFe, smul_mul_assoc, one_mul]
  · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
    have hp₁ : L_e (F (L_e w₁)) = (β : ℂ)⁻¹ • L_e w₁ := by
      change e * F (e * w₁) = (β : ℂ)⁻¹ • (e * w₁)
      rw [hF_right e w₁ hw₁, hFe, smul_mul_assoc, one_mul, mul_smul_comm]
    clear hw
    have hp₂ : L_e (F (L_e w₂)) = (β : ℂ)⁻¹ • L_e w₂ := by
      induction hw₂ using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨y, z, rfl⟩ := hu
        change e * F (e * ((y : A₂) * e * (z : A₂))) =
          (β : ℂ)⁻¹ • (e * ((y : A₂) * e * (z : A₂)))
        have hey : e * ((y : A₂) * e * (z : A₂)) = (E₁ y : A₂) * e * (z : A₂) := by
          calc e * ((y : A₂) * e * (z : A₂))
              = (e * (y : A₂) * e) * (z : A₂) := by simp [mul_assoc]
            _ = (E₁ y : A₂) * e * (z : A₂) := by rw [hbc₁.covariance_left y]
        rw [hey]
        have hEy_A₀ : (E₁ y : A₂) ∈ A₀ := hbc₁.isConditionalExpectation.map_mem y
        have hEy_A₁ : (E₁ y : A₂) ∈ A₁ := hbc₁.le hEy_A₀
        rw [hF_right ((E₁ y : A₂) * e) (z : A₂) z.2, hF_left (E₁ y : A₂) hEy_A₁ e, hFe,
          mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc e (E₁ y : A₂),
          (hbc₁.commute_subalgebra hEy_A₀).symm, mul_assoc]
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, smul_add]
      | smul c _ _ ih => rw [map_smul, map_smul, map_smul, ih, smul_comm c]
    rw [map_add, map_add, map_add, hp₁, hp₂, ← smul_add, ← map_add]

end PaperLib.StarSubalgebra.IsBasicConstruction

private lemma tl_e_ne_zero {R : Type*} [CommSemiring R] {δ : R} {n : ℕ} [Nontrivial R]
    (i : Fin (n - 1)) : TemperleyLieb.e δ i ≠ 0 :=
  TemperleyLieb.e_ne_zero i

namespace PaperLib.TemperleyLieb

/-- **Sharp Temperley–Lieb loop-parameter scaling at $\delta = \sqrt{N}$**: for `0 < N` and
`k ≥ 3`, setting loop parameter `δ = √N` and rescaled projections
`p_i = (√N)⁻¹ • TauCeti.TemperleyLieb.e (√N) i` in `TauCeti.TemperleyLieb ℝ (√N) k` satisfies
both `p_i * p_i = p_i` and `p_0 * p_1 * p_0 = N⁻¹ • p_0`. -/
theorem temperleyLieb_sqrt_scaling_relations {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : 3 ≤ k) :
    let δ := Real.sqrt N
    let p0 : TauCeti.TemperleyLieb ℝ δ k := δ⁻¹ • TauCeti.TemperleyLieb.e δ ⟨0, by omega⟩
    let p1 : TauCeti.TemperleyLieb ℝ δ k := δ⁻¹ • TauCeti.TemperleyLieb.e δ ⟨1, by omega⟩
    p0 * p0 = p0 ∧ p1 * p1 = p1 ∧ p0 * p1 * p0 = N⁻¹ • p0 := by
  intro δ p0 p1
  have hδ : δ ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hδ2 : δ * δ = N := Real.mul_self_sqrt hN.le
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [p0]
    rw [smul_mul_smul_comm, TauCeti.TemperleyLieb.e_mul_self, smul_smul, mul_assoc,
      inv_mul_cancel₀ hδ, mul_one]
  · dsimp only [p1]
    rw [smul_mul_smul_comm, TauCeti.TemperleyLieb.e_mul_self, smul_smul, mul_assoc,
      inv_mul_cancel₀ hδ, mul_one]
  · dsimp only [p0, p1]
    rw [smul_mul_smul_comm, smul_mul_smul_comm,
      TauCeti.TemperleyLieb.e_mul_e_mul_e (Or.inl rfl), smul_smul]
    congr 1
    calc δ⁻¹ * δ⁻¹ * δ⁻¹ = (δ * δ)⁻¹ * δ⁻¹ := by rw [mul_inv]
      _ = N⁻¹ * δ⁻¹ := by rw [hδ2]

/-- **Disproof of linear loop-parameter scaling $\delta = N$ with $e_i = N^{-1} \varepsilon_i$**:
for every real $N > 1$ and $k \ge 3$, setting loop parameter $\delta = N$ and
$q_i = N^{-1} \bullet \varepsilon_i$ in `TauCeti.TemperleyLieb ℝ N k` gives $q_0^2 = q_0$, YET
$q_0 q_1 q_0 = N^{-2} \bullet q_0 \ne N^{-1} \bullet q_0$! -/
theorem temperleyLieb_linear_loop_ne_inv_mul {N : ℝ} (hN : 1 < N) {k : ℕ} (hk : 3 ≤ k) :
    let q0 : TauCeti.TemperleyLieb ℝ N k := N⁻¹ • TauCeti.TemperleyLieb.e N ⟨0, by omega⟩
    let q1 : TauCeti.TemperleyLieb ℝ N k := N⁻¹ • TauCeti.TemperleyLieb.e N ⟨1, by omega⟩
    q0 * q0 = q0 ∧ q0 * q1 * q0 = (N ^ 2)⁻¹ • q0 ∧ q0 * q1 * q0 ≠ N⁻¹ • q0 := by
  intro q0 q1
  have hN0 : N ≠ 0 := by linarith
  have hq0_sq : q0 * q0 = q0 := by
    dsimp only [q0]
    rw [smul_mul_smul_comm, TauCeti.TemperleyLieb.e_mul_self, smul_smul, mul_assoc,
      inv_mul_cancel₀ hN0, mul_one]
  have hq010 : q0 * q1 * q0 = (N ^ 2)⁻¹ • q0 := by
    dsimp only [q0, q1]
    rw [smul_mul_smul_comm, smul_mul_smul_comm,
      TauCeti.TemperleyLieb.e_mul_e_mul_e (Or.inl rfl), smul_smul]
    congr 1; ring
  refine ⟨hq0_sq, hq010, ?_⟩
  rw [hq010]
  intro heq
  -- Module over `ℝ` is a vector space: `(a - b) • q0 = 0` with `a ≠ b` forces `q0 = 0`,
  -- contradicting `TemperleyLieb.e_ne_zero`!
  have hsub : ((N ^ 2)⁻¹ - N⁻¹) • q0 = 0 := by
    rw [sub_smul, heq, sub_self]
  have hcoef_ne : (N ^ 2)⁻¹ - N⁻¹ ≠ 0 := by
    intro h0
    have hinv_eq : (N ^ 2)⁻¹ = N⁻¹ := sub_eq_zero.mp h0
    have hsq_eq : N ^ 2 = N := inv_injective hinv_eq
    nlinarith
  have hq0_zero : q0 = 0 := (smul_eq_zero.mp hsub).resolve_left hcoef_ne
  have he0_zero : TauCeti.TemperleyLieb.e (R := ℝ) N (⟨0, by omega⟩ : Fin (k - 1)) = 0 := by
    have := congrArg (N • ·) hq0_zero
    dsimp only [q0] at this
    rwa [smul_smul, mul_inv_cancel₀ hN0, one_smul, smul_zero] at this
  exact tl_e_ne_zero (R := ℝ) (δ := N) (n := k) ⟨0, by omega⟩ he0_zero

end PaperLib.TemperleyLieb

namespace PaperLib.VonNeumannAlgebra

section JonesTowerAndPillars

/-- A *concrete Jones subfactor tower* of index $N \ge 1$ on a complex Hilbert space `H`: an
increasing sequence of concrete von Neumann algebras `alg k : VonNeumannAlgebra H` (`A_0 ≤ A_1 ≤ …`)
and projections `proj i : H →L[ℂ] H` (`e_{i+1}` indexed by `i : ℕ`, so `proj 0 = e_1 ∈ A_2 ∩ A_0'`)
satisfying Temperley–Lieb–Jones relations of index `N`. -/
structure JonesSubfactorTower (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : ℝ) where
  /-- Index lower bound `1 ≤ N`. -/
  one_le_index : 1 ≤ N
  /-- Increasing sequence of von Neumann algebras `A_0 ≤ A_1 ≤ A_2 ≤ …`. -/
  alg : ℕ → VonNeumannAlgebra H
  /-- Monotonicity `A_j ≤ A_k` for `j ≤ k`. -/
  alg_mono : Monotone alg
  /-- Sequence of Jones projections `proj i = e_{i + 1} ∈ B(H)`. -/
  proj : ℕ → (H →L[ℂ] H)
  /-- Every `e_{i + 1}` is a self-adjoint projection. -/
  isStarProjection_proj : ∀ i : ℕ, IsStarProjection (proj i)
  /-- `e_{i + 1} ∈ A_{i + 2}`. -/
  proj_mem_alg : ∀ i : ℕ, proj i ∈ alg (i + 2)
  /-- `e_{i + 1}` commutes with `A_i` (`proj i ∈ (alg i).commutant`). -/
  proj_mem_commutant : ∀ i : ℕ, proj i ∈ (alg i).commutant
  /-- Far-commutativity `e_{i+1} e_{j+1} = e_{j+1} e_{i+1}` for `i + 2 ≤ j`. -/
  proj_comm_of_add_two_le : ∀ {i j : ℕ}, i + 2 ≤ j → proj i * proj j = proj j * proj i
  /-- Adjacent Jones contraction `e_{i+1} e_{i+2} e_{i+1} = N⁻¹ • e_{i+1}`. -/
  proj_mul_succ_mul : ∀ i : ℕ, proj i * proj (i + 1) * proj i = (N⁻¹ : ℝ) • proj i
  /-- Adjacent Jones contraction `e_{i+2} e_{i+1} e_{i+2} = N⁻¹ • e_{i+2}`. -/
  succ_mul_proj_mul : ∀ i : ℕ, proj (i + 1) * proj i * proj (i + 1) = (N⁻¹ : ℝ) • proj (i + 1)

/-- The `k`-th *higher relative commutant* `P_k = A_0' ∩ A_k` (`(alg k).relCommutant (alg 0)`) of a
concrete Jones subfactor tower. -/
noncomputable def higherRelCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℝ} (T : JonesSubfactorTower H N) (k : ℕ) : VonNeumannAlgebra H :=
  (T.alg k).relCommutant (T.alg 0)

/-- Definitional formula for `PaperLib.VonNeumannAlgebra.higherRelCommutant`. -/
theorem higherRelCommutant_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℝ} (T : JonesSubfactorTower H N) (k : ℕ) :
    higherRelCommutant T k = (T.alg k).relCommutant (T.alg 0) := by
  rfl

/-- **Temperley–Lieb inclusion in higher relative commutants**: for every `i` with `i + 2 ≤ k`,
the Jones projection `T.proj i` ($e_{i + 1}$) belongs to `higherRelCommutant T k`
($A_0' \cap A_k$). -/
theorem jonesProj_mem_higherRelCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℝ} (T : JonesSubfactorTower H N) {i k : ℕ} (hik : i + 2 ≤ k) :
    T.proj i ∈ higherRelCommutant T k := by
  rw [higherRelCommutant_def, relCommutant_def, mem_inf]
  refine ⟨T.alg_mono hik (T.proj_mem_alg i), ?_⟩
  exact commutant_le_commutant (T.alg_mono (Nat.zero_le i)) (T.proj_mem_commutant i)

/-- **Bisch–Jones intermediate projection inclusion in $P_k$**: if `B` is an intermediate von
Neumann algebra `T.alg 0 ≤ B ≤ T.alg 1` and `pB ∈ T.alg 2` commutes with `B` (`pB ∈ B.commutant`),
then `pB ∈ higherRelCommutant T k` for every `k ≥ 2`. -/
theorem intermediate_proj_mem_higherRelCommutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℝ} (T : JonesSubfactorTower H N)
    {B : VonNeumannAlgebra H} (hA₀B : T.alg 0 ≤ B) {pB : H →L[ℂ] H}
    (hpB_alg : pB ∈ T.alg 2) (hpB_comm : pB ∈ B.commutant) {k : ℕ} (hk : 2 ≤ k) :
    pB ∈ higherRelCommutant T k := by
  rw [higherRelCommutant_def, relCommutant_def, mem_inf]
  exact ⟨T.alg_mono hk hpB_alg, commutant_le_commutant hA₀B hpB_comm⟩

private lemma isStarProjection_norm_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (x : H) : ‖p x‖ ≤ ‖x‖ := by
  by_cases h0 : p x = 0
  · simp [h0]
  · have hpos : 0 < ‖p x‖ := norm_pos_iff.mpr h0
    have hsq : ‖p x‖ * ‖p x‖ ≤ ‖x‖ * ‖p x‖ := by
      calc ‖p x‖ * ‖p x‖ = (⟪p x, p x⟫_ℂ).re := by
            rw [← sq, inner_self_eq_norm_sq_to_K]; norm_cast
        _ = (⟪x, (star p * p) x⟫_ℂ).re := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
              Function.comp_apply, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
        _ = (⟪x, p x⟫_ℂ).re := by
            rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
        _ ≤ ‖⟪x, p x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖p x‖ := norm_inner_le_norm _ _
    exact le_of_mul_le_mul_right hsq hpos

private lemma isStarProjection_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p : H →L[ℂ] H) (hp : IsStarProjection p) :
    ‖p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (isStarProjection_norm_apply_le p hp x).trans_eq (one_mul _).symm

private lemma countable_abelian_proj_seq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsAbelian) :
    ∃ z : ℕ → H →L[ℂ] H,
      (∀ n, z n ∈ M) ∧ (∀ n, IsStarProjection (z n)) ∧ (∀ i j, z i * z j = z j * z i) ∧
      (∀ p : H →L[ℂ] H, p ∈ M → IsStarProjection p →
        ∃ nk : ℕ → ℕ, ∀ w : H,
          Filter.Tendsto (fun k ↦ z (nk k) w) Filter.atTop (𝓝 (p w))) := by
  classical
  let Z : Set (H →L[ℂ] H) := {p | p ∈ M ∧ IsStarProjection p}
  have h1Z : (1 : H →L[ℂ] H) ∈ Z :=
    ⟨M.one_mem, ⟨mul_one (1 : H →L[ℂ] H), ContinuousLinearMap.adjoint_id⟩⟩
  let Φ : (H →L[ℂ] H) → (ℕ → H) := fun T k ↦ T (TopologicalSpace.denseSeq H k)
  let Y : Set (ℕ → H) := Φ '' Z
  have : Nonempty Y := ⟨⟨Φ (1 : H →L[ℂ] H), 1, h1Z, rfl⟩⟩
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : SecondCountableTopology (ℕ → H) := inferInstance
  have : SecondCountableTopology Y := inferInstance
  have : SeparableSpace Y := inferInstance
  let d : ℕ → Y := TopologicalSpace.denseSeq Y
  have hz_ex : ∀ n : ℕ, ∃ p ∈ Z, Φ p = (d n).1 := fun n ↦ (d n).2
  choose z hzZ hzΦ using hz_ex
  refine ⟨z, fun n ↦ (hzZ n).1, fun n ↦ (hzZ n).2,
    fun i j ↦ hM.comm (hzZ i).1 (hzZ j).1, fun p hpM hpProj ↦ ?_⟩
  let yp : Y := ⟨Φ p, p, ⟨hpM, hpProj⟩, rfl⟩
  have hyp_cl : yp ∈ closure (Set.range d) := by
    rw [(TopologicalSpace.denseRange_denseSeq Y).closure_eq]
    exact Set.mem_univ yp
  obtain ⟨yk, hyk_mem, hyk_tend⟩ := mem_closure_iff_seq_limit.mp hyp_cl
  choose nk hnk_eq using hyk_mem
  have hnk_coord : ∀ m : ℕ,
      Filter.Tendsto (fun k ↦ z (nk k) (TopologicalSpace.denseSeq H m)) Filter.atTop
        (𝓝 (p (TopologicalSpace.denseSeq H m))) := fun m ↦ by
    have hcont : Continuous (fun y : Y ↦ y.1 m) :=
      (continuous_apply m).comp continuous_subtype_val
    have hcomp := (hcont.tendsto yp).comp hyk_tend
    refine hcomp.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    have hm_eq := congrArg (fun y : Y ↦ y.1 m) (hnk_eq k)
    exact ((congrFun (hzΦ (nk k)) m).trans hm_eq).symm
  refine ⟨nk, fun w ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq H) w (ε / 3)
    (by positivity)
  rw [dist_comm, dist_eq_norm, norm_sub_rev] at hm
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hnk_coord m) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : ‖z (nk k) (w - TopologicalSpace.denseSeq H m)‖ < ε / 3 :=
    (isStarProjection_norm_apply_le (z (nk k)) (hzZ (nk k)).2 _).trans_lt hm
  have h2 : ‖z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)‖ <
      ε / 3 := by
    simpa [dist_eq_norm] using hK k hk
  have h3 : ‖p (TopologicalSpace.denseSeq H m - w)‖ < ε / 3 := by
    have hnorm : ‖TopologicalSpace.denseSeq H m - w‖ =
        ‖w - TopologicalSpace.denseSeq H m‖ := norm_sub_rev _ _
    exact (isStarProjection_norm_apply_le p hpProj _).trans_lt (hnorm ▸ hm)
  have hsplit : z (nk k) w - p w =
      z (nk k) (w - TopologicalSpace.denseSeq H m) +
        (z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)) +
        p (TopologicalSpace.denseSeq H m - w) := by
    rw [map_sub, map_sub]; abel
  rw [dist_eq_norm, hsplit]
  calc ‖z (nk k) (w - TopologicalSpace.denseSeq H m) +
        (z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)) +
        p (TopologicalSpace.denseSeq H m - w)‖
      ≤ ‖z (nk k) (w - TopologicalSpace.denseSeq H m) +
          (z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m))‖ +
          ‖p (TopologicalSpace.denseSeq H m - w)‖ := norm_add_le _ _
    _ ≤ ‖z (nk k) (w - TopologicalSpace.denseSeq H m)‖ +
          ‖z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)‖ +
          ‖p (TopologicalSpace.denseSeq H m - w)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

private lemma summable_cantor_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n)) :
    Summable fun n : ℕ ↦ ((2 / (3 : ℝ) ^ (n + 1) : ℝ) : ℂ) • z n := by
  have hgeom : Summable fun n : ℕ ↦ (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := by
    have hs : Summable fun n : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ)
    refine hs.congr fun n ↦ ?_
    rw [pow_succ']; ring
  refine hgeom.of_norm_bounded fun n ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 / (3 : ℝ) ^ (n + 1)) * ‖z n‖ ≤ (2 / (3 : ℝ) ^ (n + 1)) * 1 := by
        gcongr; exact isStarProjection_norm_le (z n) (hz n)
    _ = 2 * (1 / 3 : ℝ) ^ (n + 1) := by rw [mul_one, one_div, inv_pow]; ring

private lemma comm_proj_of_comm_cantor_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i)
    (R : H →L[ℂ] H)
    (hRT : R * (∑' n : ℕ, ((2 / (3 : ℝ) ^ (n + 1) : ℝ) : ℂ) • z n) =
      (∑' n : ℕ, ((2 / (3 : ℝ) ^ (n + 1) : ℝ) : ℂ) • z n) * R) :
    ∀ n : ℕ, R * z n = z n * R := by
  let c : ℕ → ℂ := fun k ↦ ((2 / (3 : ℝ) ^ (k + 1) : ℝ) : ℂ)
  let T : H →L[ℂ] H := ∑' n : ℕ, c n • z n
  have hsumT : Summable fun n : ℕ ↦ c n • z n := summable_cantor_proj z hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let s : ℂ := (((3 : ℝ) ^ (n + 1) / 2 : ℝ) : ℂ)
    let Sn : H →L[ℂ] H := s • (T - ∑ k ∈ Finset.range n, c k • z k)
    let Rn : H →L[ℂ] H :=
      ∑' m : ℕ, (((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n)
    have hsum_tail : Summable fun k : ℕ ↦ c (k + n) • z (k + n) :=
      (summable_nat_add_iff n).mpr hsumT
    have hsum_tail1 : Summable fun m : ℕ ↦ c (m + 1 + n) • z (m + 1 + n) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_tail
      refine h1.congr fun m ↦ ?_
      simp only [add_assoc, add_comm 1 n]
    have hsumRn : Summable fun m : ℕ ↦
        (((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n) := by
      refine (hsum_tail1.const_smul s).congr fun m ↦ ?_
      dsimp only [s, c]
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      rw [show m + 1 + n + 1 = (n + 1) + (m + 1) by omega, pow_add (3 : ℝ) (n + 1) (m + 1)]
      have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    have hSn_eq : Sn = z n + Rn := by
      have hsplit1 : T - ∑ k ∈ Finset.range n, c k • z k = ∑' k : ℕ, c (k + n) • z (k + n) :=
        sub_eq_of_eq_add' (hsumT.sum_add_tsum_nat_add n).symm
      have hsplit2 : ∑' k : ℕ, c (k + n) • z (k + n) =
          c n • z n + ∑' m : ℕ, c (m + 1 + n) • z (m + 1 + n) := by
        rw [hsum_tail.tsum_eq_zero_add, zero_add]
      dsimp only [Sn]
      rw [hsplit1, hsplit2, smul_add, smul_smul]
      have hsc : s * c n = 1 := by
        dsimp only [s, c]
        rw [← Complex.ofReal_mul]
        have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        rw [show (3 : ℝ) ^ (n + 1) / 2 * (2 / (3 : ℝ) ^ (n + 1)) = 1 by field_simp,
          Complex.ofReal_one]
      rw [hsc, one_smul]
      congr 1
      rw [← hsum_tail1.tsum_const_smul s]
      refine tsum_congr fun m ↦ ?_
      dsimp only [s, c]
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      rw [show m + 1 + n + 1 = (n + 1) + (m + 1) by omega, pow_add (3 : ℝ) (n + 1) (m + 1)]
      have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    have hRSn : R * Sn = Sn * R := by
      dsimp only [Sn]
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hRT]
      congr 2
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [mul_smul_comm, smul_mul_assoc, ih k hk]
    have hzn_Rn : z n * Rn = Rn * z n := by
      dsimp only [Rn]
      have hL : z n * ∑' m : ℕ, (((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n) =
          ∑' m : ℕ, ((((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • (z n * z (m + 1 + n))) := by
        have hmul := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (z n)).map_tsum hsumRn
        simpa [mul_smul_comm] using hmul
      have hR : (∑' m : ℕ, (((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n)) * z n =
          ∑' m : ℕ, ((((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • (z (m + 1 + n) * z n)) := by
        have hmul := ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (z n)).map_tsum hsumRn
        simpa [smul_mul_assoc] using hmul
      rw [hL, hR]
      refine tsum_congr fun m ↦ ?_
      rw [hcomm n (m + 1 + n)]
    have hnorm_Rn : ‖Rn‖ ≤ 1 / 2 := by
      have hgeom : Summable fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + 1) := by
        have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (1 / 3 : ℝ)
        exact hs.congr fun m ↦ (pow_succ' (1 / 3 : ℝ) m).symm
      have hsumRn_norm : Summable fun m : ℕ ↦
          ‖(((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n)‖ := by
        refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc (1 / (3 : ℝ) ^ (m + 1)) * ‖z (m + 1 + n)‖
            ≤ (1 / (3 : ℝ) ^ (m + 1)) * 1 := by
              gcongr; exact isStarProjection_norm_le _ (hz (m + 1 + n))
          _ = (1 / 3 : ℝ) ^ (m + 1) := by rw [mul_one, one_div_pow]
      have hbd : ‖Rn‖ ≤ ∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1) := by
        calc ‖Rn‖ ≤ ∑' m : ℕ,
              ‖(((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n)‖ :=
            norm_tsum_le_tsum_norm hsumRn_norm
          _ ≤ ∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1) := by
            refine hsumRn_norm.tsum_le_tsum (fun m ↦ ?_) hgeom
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            calc (1 / (3 : ℝ) ^ (m + 1)) * ‖z (m + 1 + n)‖
                ≤ (1 / (3 : ℝ) ^ (m + 1)) * 1 := by
                  gcongr; exact isStarProjection_norm_le _ (hz (m + 1 + n))
              _ = (1 / 3 : ℝ) ^ (m + 1) := by rw [mul_one, one_div_pow]
      have hval : (∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1)) = 1 / 2 := by
        have hts : (∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1)) =
            (1 / 3 : ℝ) * ∑' m : ℕ, (1 / 3 : ℝ) ^ m := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ pow_succ' (1 / 3 : ℝ) m
        rw [hts, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      exact hbd.trans_eq hval
    have h_lower : ∀ u : H, ‖u‖ ≤ ‖(1 + Rn) u‖ := fun u ↦ by
      have hre_nonneg : 0 ≤ (⟪u, Rn u⟫_ℂ).re := by
        let φ : (H →L[ℂ] H) →L[ℝ] ℝ :=
          { toFun := fun A ↦ (⟪u, A u⟫_ℂ).re
            map_add' := fun A B ↦ by simp
            map_smul' := fun r A ↦ by
              change (⟪u, (r • A) u⟫_ℂ).re = r * (⟪u, A u⟫_ℂ).re
              rw [smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
            cont := Complex.continuous_re.comp
              (continuous_const.inner (ContinuousLinearMap.apply ℂ H u).continuous) }
        have htsum_re : (⟪u, Rn u⟫_ℂ).re =
            ∑' m : ℕ, φ ((((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n)) :=
          (HasSum.tsum_eq (hsumRn.hasSum.map φ.toAddMonoidHom φ.continuous)).symm
        rw [htsum_re]
        refine tsum_nonneg fun m ↦ ?_
        change (⟪u, ((((1 / (3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) • z (m + 1 + n)) u⟫_ℂ).re ≥ 0
        rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        have hzm : IsStarProjection (z (m + 1 + n)) := hz (m + 1 + n)
        have hinner : (⟪u, z (m + 1 + n) u⟫_ℂ).re = ‖z (m + 1 + n) u‖ ^ 2 := by
          calc (⟪u, z (m + 1 + n) u⟫_ℂ).re
              = (⟪u, (star (z (m + 1 + n)) * z (m + 1 + n)) u⟫_ℂ).re := by
                  rw [hzm.isSelfAdjoint.star_eq, hzm.isIdempotentElem.eq]
            _ = (⟪z (m + 1 + n) u, z (m + 1 + n) u⟫_ℂ).re := by
                  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
                    Function.comp_apply, ContinuousLinearMap.star_eq_adjoint,
                    ContinuousLinearMap.adjoint_inner_right]
            _ = ‖z (m + 1 + n) u‖ ^ 2 := by
                  rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hinner]
        positivity
      have hsq : ‖u‖ ^ 2 ≤ ‖(1 + Rn) u‖ ^ 2 := by
        change ‖u‖ ^ 2 ≤ ‖u + Rn u‖ ^ 2
        rw [norm_add_sq (𝕜 := ℂ)]
        have hre' : 0 ≤ RCLike.re ⟪u, Rn u⟫_ℂ := hre_nonneg
        nlinarith [sq_nonneg ‖Rn u‖]
      exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg ((1 + Rn) u))).mp hsq
    have h_surj : Function.Surjective (⇑((1 : H →L[ℂ] H) + Rn)) := by
      have hlt : ‖-Rn‖ < 1 := by rw [norm_neg]; linarith
      obtain ⟨U, hU⟩ := IsUnit.one_sub_of_norm_lt_one hlt
      rw [sub_neg_eq_add] at hU
      intro w
      refine ⟨((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w, ?_⟩
      rw [← hU]
      change ((U * U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) w = w
      rw [mul_inv_cancel]
      rfl
    have hzn_idem : z n * z n = z n := (hz n).isIdempotentElem.eq
    have hzn_orth : z n * (1 - z n) = 0 := by rw [mul_sub, mul_one, hzn_idem, sub_self]
    have h_orth_zn : (1 - z n) * z n = 0 := by rw [sub_mul, one_mul, hzn_idem, sub_self]
    have hSn_comm_zn : Sn * z n = z n * Sn := by
      rw [hSn_eq, add_mul, mul_add, hzn_Rn]
    have hSn_comm_one_sub : Sn * (1 - z n) = (1 - z n) * Sn := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hSn_comm_zn]
    let X : H →L[ℂ] H := (1 - z n) * R * z n
    have hRX_eq : Rn * X = X * (1 + Rn) := by
      have hSX : Sn * X = X * Sn := by
        dsimp only [X]
        calc Sn * ((1 - z n) * R * z n)
            = (Sn * (1 - z n)) * R * z n := by simp [mul_assoc]
          _ = ((1 - z n) * Sn) * R * z n := by rw [hSn_comm_one_sub]
          _ = (1 - z n) * (Sn * R) * z n := by simp [mul_assoc]
          _ = (1 - z n) * (R * Sn) * z n := by rw [hRSn]
          _ = (1 - z n) * R * (Sn * z n) := by simp [mul_assoc]
          _ = (1 - z n) * R * (z n * Sn) := by rw [hSn_comm_zn]
          _ = ((1 - z n) * R * z n) * Sn := by simp [mul_assoc]
      have hLHS : Sn * X = Rn * X := by
        rw [hSn_eq, add_mul]
        have h0 : z n * X = 0 := by
          dsimp only [X]; rw [← mul_assoc, ← mul_assoc, hzn_orth, zero_mul, zero_mul]
        rw [h0, zero_add]
      have hRHS : X * Sn = X * (1 + Rn) := by
        have hXz : X * z n = X := by dsimp only [X]; rw [mul_assoc, hzn_idem]
        rw [hSn_eq, mul_add, mul_add, mul_one, hXz]
      exact hLHS.symm.trans (hSX.trans hRHS)
    have hX_zero : X = 0 := by
      have hX_le : ‖X‖ ≤ (1 / 2 : ℝ) * ‖X‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        obtain ⟨u, rfl⟩ := h_surj w
        calc ‖X ((1 + Rn) u)‖ = ‖(X * (1 + Rn)) u‖ := rfl
          _ = ‖(Rn * X) u‖ := by rw [hRX_eq]
          _ = ‖Rn (X u)‖ := rfl
          _ ≤ ‖Rn‖ * ‖X u‖ := ContinuousLinearMap.le_opNorm Rn (X u)
          _ ≤ (1 / 2 : ℝ) * (‖X‖ * ‖u‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm X u
          _ ≤ (1 / 2 : ℝ) * (‖X‖ * ‖(1 + Rn) u‖) := by
              gcongr; exact h_lower u
          _ = (1 / 2 : ℝ) * ‖X‖ * ‖(1 + Rn) u‖ := by ring
      have hnorm0 : ‖X‖ = 0 := le_antisymm (by linarith) (norm_nonneg X)
      exact norm_eq_zero.mp hnorm0
    let Y : H →L[ℂ] H := z n * R * (1 - z n)
    have hSY_eq : (1 + Rn) * Y = Y * Rn := by
      have hSY : Sn * Y = Y * Sn := by
        dsimp only [Y]
        calc Sn * (z n * R * (1 - z n))
            = (Sn * z n) * R * (1 - z n) := by simp [mul_assoc]
          _ = (z n * Sn) * R * (1 - z n) := by rw [hSn_comm_zn]
          _ = z n * (Sn * R) * (1 - z n) := by simp [mul_assoc]
          _ = z n * (R * Sn) * (1 - z n) := by rw [hRSn]
          _ = z n * R * (Sn * (1 - z n)) := by simp [mul_assoc]
          _ = z n * R * ((1 - z n) * Sn) := by rw [hSn_comm_one_sub]
          _ = (z n * R * (1 - z n)) * Sn := by simp [mul_assoc]
      have hLHS : Sn * Y = (1 + Rn) * Y := by
        have hzY : z n * Y = Y := by dsimp only [Y]; rw [← mul_assoc, ← mul_assoc, hzn_idem]
        rw [hSn_eq, add_mul, add_mul, one_mul, hzY]
      have hRHS : Y * Sn = Y * Rn := by
        rw [hSn_eq, mul_add]
        have h0 : Y * z n = 0 := by
          dsimp only [Y]; rw [mul_assoc, h_orth_zn, mul_zero]
        rw [h0, zero_add]
      exact hLHS.symm.trans (hSY.trans hRHS)
    have hY_zero : Y = 0 := by
      have hY_le : ‖Y‖ ≤ (1 / 2 : ℝ) * ‖Y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        calc ‖Y w‖ ≤ ‖(1 + Rn) (Y w)‖ := h_lower (Y w)
          _ = ‖((1 + Rn) * Y) w‖ := rfl
          _ = ‖(Y * Rn) w‖ := by rw [hSY_eq]
          _ = ‖Y (Rn w)‖ := rfl
          _ ≤ ‖Y‖ * ‖Rn w‖ := ContinuousLinearMap.le_opNorm Y (Rn w)
          _ ≤ ‖Y‖ * ((1 / 2 : ℝ) * ‖w‖) := by
              gcongr
              calc ‖Rn w‖ ≤ ‖Rn‖ * ‖w‖ := ContinuousLinearMap.le_opNorm Rn w
                _ ≤ (1 / 2 : ℝ) * ‖w‖ := by gcongr
          _ = (1 / 2 : ℝ) * ‖Y‖ * ‖w‖ := by ring
      have hnorm0 : ‖Y‖ = 0 := le_antisymm (by linarith) (norm_nonneg Y)
      exact norm_eq_zero.mp hnorm0
    have hL : R * z n = z n * R * z n := by
      have h1 : (1 - z n) * (R * z n) = 0 := by simpa [X, mul_assoc] using hX_zero
      rw [sub_mul, one_mul] at h1
      exact sub_eq_zero.mp h1
    have hR : z n * R = z n * R * z n := by
      have h1 : (z n * R) * (1 - z n) = 0 := by simpa [Y, mul_assoc] using hY_zero
      rw [mul_sub, mul_one] at h1
      exact sub_eq_zero.mp h1
    exact hL.trans hR.symm

private lemma exists_selfAdjoint_gen_of_isAbelian {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsAbelian) :
    ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ adjoin ({T} : Set (H →L[ℂ] H)) = M := by
  obtain ⟨z, hzM, hzProj, hzComm, hzDense⟩ := countable_abelian_proj_seq hM
  have hadj_z : adjoin (Set.range z) = M := by
    apply le_antisymm
    · refine adjoin_le_iff.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact hzM n
    · rw [← commutant_commutant (adjoin (Set.range z)), ← commutant_commutant M]
      refine commutant_le_commutant fun R hR ↦ ?_
      rw [mem_commutant_iff_forall_isStarProjection]
      intro p hpM hpProj
      obtain ⟨nk, hnk⟩ := hzDense p hpM hpProj
      rw [Commute, SemiconjBy]
      ext w
      change R (p w) = p (R w)
      have hR_lim : Filter.Tendsto (fun k ↦ R (z (nk k) w)) Filter.atTop (𝓝 (R (p w))) :=
        R.continuous.continuousAt.tendsto.comp (hnk w)
      have hL_lim : Filter.Tendsto (fun k ↦ z (nk k) (R w)) Filter.atTop (𝓝 (p (R w))) :=
        hnk (R w)
      have heq_seq : (fun k ↦ R (z (nk k) w)) = (fun k ↦ z (nk k) (R w)) := by
        funext k
        have hcomm_k : R * z (nk k) = z (nk k) * R :=
          (mem_commutant_iff.mp hR (z (nk k)) (subset_adjoin _ ⟨nk k, rfl⟩)).symm
        exact DFunLike.congr_fun hcomm_k w
      rw [heq_seq] at hR_lim
      exact tendsto_nhds_unique hR_lim hL_lim
  let c : ℕ → ℂ := fun n ↦ ((2 / (3 : ℝ) ^ (n + 1) : ℝ) : ℂ)
  let T : H →L[ℂ] H := ∑' n : ℕ, c n • z n
  have hsumT : Summable fun n : ℕ ↦ c n • z n := summable_cantor_proj z hzProj
  have hT_sa : IsSelfAdjoint T := by
    change star T = T
    have hcont_star : Continuous (star : (H →L[ℂ] H) → (H →L[ℂ] H)) := continuous_star
    let starHom : (H →L[ℂ] H) →+ (H →L[ℂ] H) :=
      { toFun := star
        map_zero' := star_zero _
        map_add' := star_add }
    have hts' : star T = ∑' n : ℕ, star (c n • z n) :=
      (HasSum.tsum_eq (hsumT.hasSum.map starHom hcont_star)).symm
    rw [hts']
    refine tsum_congr fun n ↦ ?_
    rw [star_smul, (hzProj n).isSelfAdjoint.star_eq]
    dsimp only [c]
    simp
  have hT_mem : T ∈ M := by
    rw [← commutant_commutant M, mem_commutant_iff]
    intro S hS
    have hL : S * T = ∑' n : ℕ, c n • (S * z n) := by
      have hmul := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) S).map_tsum hsumT
      simpa [mul_smul_comm] using hmul
    have hR : T * S = ∑' n : ℕ, c n • (z n * S) := by
      have hmul := ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip S).map_tsum hsumT
      simpa [smul_mul_assoc] using hmul
    rw [hL, hR]
    refine tsum_congr fun n ↦ ?_
    congr 1
    exact (mem_commutant_iff.mp hS (z n) (hzM n)).symm
  refine ⟨T, hT_sa, le_antisymm (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hT_mem)) ?_⟩
  rw [← hadj_z, ← commutant_commutant (adjoin (Set.range z)),
    ← commutant_commutant (adjoin ({T} : Set (H →L[ℂ] H)))]
  refine commutant_le_commutant fun R hR ↦ ?_
  have hRT : R * T = T * R :=
    (mem_commutant_iff.mp hR T (subset_adjoin _ rfl)).symm
  have hR_comm_z := comm_proj_of_comm_cantor_tsum z hzProj hzComm R hRT
  rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]
  rintro x (⟨n, rfl⟩ | hx)
  · exact (hR_comm_z n).symm
  · rw [Set.mem_star] at hx
    rcases hx with ⟨n, hn⟩
    have hx_eq : x = z n := by
      calc x = star (star x) := (star_star x).symm
        _ = star (z n) := by rw [← hn]
        _ = z n := (hzProj n).isSelfAdjoint.star_eq
    rw [hx_eq]
    exact (hR_comm_z n).symm

/-- **von Neumann's abelian spectral generation and central factor-reduction theorem**
(von Neumann 1949, *Ann. of Math.* **50**, 401–485): on a separable complex Hilbert space `H`,
every abelian von Neumann algebra `A ≤ B(H)` is generated as a von Neumann algebra by a single
self-adjoint operator `T ∈ A` (`A = adjoin {T}`), and for any von Neumann algebra `M ≤ B(H)` its
center `M.center` is abelian and therefore generated by a single self-adjoint central observable. -/
theorem vonNeumann_abelian_and_central_decomposition.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    (M.IsAbelian → ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ adjoin ({T} : Set (H →L[ℂ] H)) = M) ∧
    (∃ Z : H →L[ℂ] H, IsSelfAdjoint Z ∧ adjoin ({Z} : Set (H →L[ℂ] H)) = M.center) := by
  refine ⟨fun hM ↦ exists_selfAdjoint_gen_of_isAbelian hM, ?_⟩
  have hcenter_abel : M.center.IsAbelian := by
    rw [isAbelian_iff]
    intro x hx
    rw [mem_commutant_iff]
    intro y hy
    rw [center_def, mem_inf] at hx hy
    exact (mem_commutant_iff.mp hy.2 x hx.1).symm
  exact exists_selfAdjoint_gen_of_isAbelian hcenter_abel

/-- **Connes's amenable ICC group factor hyperfiniteness theorem**
(Connes 1976, *Ann. of Math.* **104**(1), 73–115, Theorem 6 & Theorem 7.1): for any countable
infinite amenable discrete group `Γ` with infinite conjugacy classes, the group von Neumann algebra
`groupVonNeumannAlgebra Γ` is injective, approximately finite-dimensional, and $*$-isomorphic to any
separable injective Type $\mathrm{II}_1$ factor `R`. -/
theorem connes_amenable_icc_groupVonNeumannAlgebra_hyperfinite.{u, v}
    {Γ : Type u} [Group Γ] [Countable Γ] [Infinite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hamen : Amenable Γ) (hicc : ∀ g : Γ, g ≠ 1 → Set.Infinite {h * g * h⁻¹ | h : Γ}) :
    (groupVonNeumannAlgebra Γ).IsInjective ∧
    (groupVonNeumannAlgebra Γ).IsAFD ∧
    (∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [SeparableSpace H] (R : VonNeumannAlgebra H) (D : R → ℝ≥0∞),
      R.IsInjective → StarProjection.IsTypeII1Factor R D →
      Nonempty (groupVonNeumannAlgebra Γ ≃⋆ₐ[ℂ] R)) := by
  have : SeparableSpace (lp (fun _ : Γ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinj : (groupVonNeumannAlgebra Γ).IsInjective :=
    @isInjective_groupVonNeumannAlgebra_of_amenable Γ _ _ _ hamen
  have hafd : (groupVonNeumannAlgebra Γ).IsAFD :=
    (connes_haagerup_isInjective_iff_isAFD (groupVonNeumannAlgebra Γ)).mp hinj
  have hII1 : StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra Γ)
      (fun x ↦ ENNReal.ofReal (groupTrace Γ x).re) :=
    isTypeII1Factor_groupVonNeumannAlgebra_of_icc hicc
  exact ⟨hinj, hafd, fun R D hR hRD ↦ connes_injective_typeII1_factor_unique hinj hR hII1 hRD⟩

end JonesTowerAndPillars

end PaperLib.VonNeumannAlgebra

