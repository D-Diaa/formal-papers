module

public import PaperLib.Geometry.RealAlgebraic.ElekesSzaboBase
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Geometry.RealAlgebraic.AdditiveCoordFrobenius
import PaperLib.Geometry.RealAlgebraic.AdditiveCoordPDE
import PaperLib.Geometry.RealAlgebraic.AdditiveCoordSlicing
import PaperLib.Geometry.RealAlgebraic.CadGridCounting
import PaperLib.Geometry.RealAlgebraic.CellDecomposition
import PaperLib.Geometry.RealAlgebraic.CoprimeGridBound
import PaperLib.Geometry.RealAlgebraic.PlanarGridReduction
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Product
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Higher-Dimensional Semialgebraic Elekes–Szabó Dichotomy via Raz–Sharir–de Zeeuw

This module proves strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the four-dimensional algebraic Elekes–Szabó theorem of O. E. Raz, M. Sharir,
and F. de Zeeuw (*The Elekes–Szabó Theorem in Four Dimensions*, *Israel Journal of Mathematics*
**227**(2) (2018), 663–690, Theorem 1.1) in Lean as
`PaperLib.RealAlgebraic.raz_sharir_de_zeeuw_elekes_szabo_four` (deduced from the Pach–Sharir
real-point / complex-curve incidence theorem
`PlanarIncidence.pach_sharir_real_pts_complex_curve_incidences` via
`PaperLib.Geometry.RealAlgebraic.CoprimeGridBound`,
`PaperLib.Geometry.RealAlgebraic.ProductFiberPDE`,
`PaperLib.Geometry.RealAlgebraic.PlanarGridReduction`, and
`PaperLib.Geometry.RealAlgebraic.AdditiveCoordFrobenius`), and deduces the higher-dimensional
semialgebraic Elekes–Szabó dichotomy for all $s \ge 4$
(`PaperLib.RealAlgebraic.semialgebraic_elekes_szabo_dichotomy`) by combining:
1. Open-cube Nash CAD decomposition (`PaperLib.Geometry.RealAlgebraic.CellDecomposition`),
2. Dimension-based CAD Cartesian grid bounds for cells and bad-slice loci of codimension at least
   $2$ (`PaperLib.Geometry.RealAlgebraic.CadGridCounting`),
3. Minimal-degree irreducible defining polynomial extraction on codimension-one Nash cells
   (`PaperLib.Geometry.RealAlgebraic.AdditiveCoordPDE`),
4. Constructive real-analytic Frobenius integrability for the additive coordinate ratio PDE
   (`PaperLib.Geometry.RealAlgebraic.AdditiveCoordFrobenius`), and
5. Bézout polynomial slicing from $s \ge 4$ variables down to four variables
   (`PaperLib.Geometry.RealAlgebraic.AdditiveCoordSlicing`).

Three standard-Lean-axioms witnesses are included in this module verifying non-vacuity
of the four-dimensional algebraic theorem on the bilinear hypersurface
$X_0 X_1 + X_2 X_3 - 1 = 0$ and sharpness of both the non-additivity and non-degeneracy
hypotheses at the $s = 4$ threshold.

## Main results

- `PaperLib.RealAlgebraic.raz_sharir_de_zeeuw_elekes_szabo_four`: theorem proving Theorem 1.1 of
  Raz, Sharir, and de Zeeuw (2018), *Israel J. Math.* 227(2), 663–690, from Pach–Sharir planar
  incidences (`PlanarGridReduction`), Bézout/resultant coprime grid bounds (`CoprimeGridBound`),
  and real-analytic Frobenius integrability (`AdditiveCoordFrobenius`).
- `PaperLib.RealAlgebraic.semialgebraic_elekes_szabo_dichotomy`: exclusive dichotomy for every
  semialgebraic $Q \subseteq \mathbb{R}^s$ ($s \ge 4$) with finite-to-one $(s - 1)$-coordinate
  projections between `∃ c > 0, HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c` and
  `HasAnalyticAdditiveCoordRep s Q`.
- `PaperLib.RealAlgebraic.semialgebraic_elekes_szabo_smooth_dichotomy`: smooth
  $C^\infty$ (`ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) exclusive dichotomy for $s \ge 4$.
- `PaperLib.RealAlgebraic.exists_hasSemialgebraicGridBound_of_not_hasSmoothAdditiveCoordRep`:
  grid-bound criterion under `¬ HasSmoothAdditiveCoordRep s Q`.
- `PaperLib.RealAlgebraic.exists_hasSemialgebraicGridBound_of_not_hasAnalyticAdditiveCoordRep`:
  grid-bound criterion under `¬ HasAnalyticAdditiveCoordRep s Q`.
- `PaperLib.RealAlgebraic.exists_hasSemialgebraicGridBound_bilinear_four`: concrete grid bound for
  $\{X_0 X_1 + X_2 X_3 - 1 = 0\} \subseteq \mathbb{R}^4$.
- `PaperLib.RealAlgebraic.bilinear_four_satisfies_raz_sharir_de_zeeuw_hyps`,
  `PaperLib.RealAlgebraic.sumZeroHyperplane_four_sharpness`,
  `PaperLib.RealAlgebraic.threeVarSum_four_sharpness`: standard-Lean-axioms non-vacuity and
  sharpness witnesses at $s = 4$.

## References

* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel Journal of Mathematics **227**(2) (2018), 663–690, Theorem 1.1.
* J. Pach and M. Sharir, *On the number of incidences between points and curves*,
  Combinatorics, Probability and Computing **7**(1) (1998), 121–127.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 36, Springer, 1998, Proposition 2.9.10.
-/

public section

open Filter Function MvPolynomial Set Topology
open TauCeti (IsCAD IsSemialgebraic semialgebraicDim)
open RealAlgebraic (IsNashDiffeomorphismOn IsNashSubmanifold exists_isCAD_nash_openCube openCube)
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

/-- **Raz–Sharir–de Zeeuw Four-Dimensional Algebraic Elekes–Szabó Theorem**
(O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
*Israel Journal of Mathematics* **227**(2) (2018), 663–690, Theorem 1.1):
for every degree bound $d \in \mathbb{N}$, there exists a constant $c > 0$ depending only on $d$
such that every irreducible polynomial $F \in \mathbb{R}[X_0, X_1, X_2, X_3]$ of total degree at
most $d$ with all four first partial derivatives nonzero whose zero locus
$\{x \in \mathbb{R}^4 \mid F(x) = 0\}$ admits no local real-analytic additive coordinate
representation satisfies the uniform Cartesian grid intersection bound $|P| \le c n^{8/3}$
(`PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound`,
`HasCartesianGridBound 4 {x | eval x F = 0} ((4 : ℝ) - 4 / 3) c`). -/
theorem raz_sharir_de_zeeuw_elekes_szabo_four (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : MvPolynomial (Fin 4) ℝ),
        F.totalDegree ≤ d →
        Irreducible F →
        (∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0) →
        ¬ HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} →
        HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
          ((4 : ℝ) - 4 / 3) c := by
  classical
  obtain ⟨c_fv, hc_fv_pos, hfv⟩ := elekes_szabo_four_of_not_dvd_additiveRatioPDE d
  let c : ℝ := max 1 (max (4 * (coprimeGridConst 4 d : ℝ)) c_fv)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_cop : (coprimeGridConst 4 d : ℝ) ≤ c := by
    have h4 : (coprimeGridConst 4 d : ℝ) ≤ 4 * (coprimeGridConst 4 d : ℝ) := by
      linarith [show (0 : ℝ) ≤ coprimeGridConst 4 d by positivity]
    exact h4.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc_sing : 4 * (coprimeGridConst 4 d : ℝ) ≤ c :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc_fv : c_fv ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, hc_pos, fun F hdeg hF hderiv hnot ↦ ?_⟩
  by_cases hFC : Irreducible (F.map (algebraMap ℝ ℂ))
  · by_cases hsing : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x F = 0 →
        ∃ r : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv r F) = 0
    · exact (hasSemialgebraicGridBound_singularLocus_of_irreducible d hdeg hF hderiv hsing).mono
        hc_sing
    · push Not at hsing
      obtain ⟨p, hpF, hp_grad⟩ := hsing
      by_cases hall : ∀ i₀ i₁ i₂ i₃ : Fin 4,
          i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F
      · exfalso
        exact hnot (hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE (by decide : 4 ≤ 4) hall
          hpF hp_grad (fun _ ↦ ⟨isOpen_univ, Set.mem_univ _⟩) rfl)
      · push Not at hall
        obtain ⟨i₀, i₁, i₂, i₃, h01, h02, h03, h12, h13, h23, hndvd⟩ := hall
        let f : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
        have hf_inj : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b <;>
            simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
              h12.symm, h13.symm, h23.symm] at hab ⊢
        let e : Equiv.Perm (Fin 4) :=
          Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
        let F' : MvPolynomial (Fin 4) ℝ := MvPolynomial.rename e.symm F
        have hF'_deg : F'.totalDegree ≤ d :=
          (MvPolynomial.totalDegree_rename_le e.symm F).trans hdeg
        have hF'C_irr : Irreducible (F'.map (algebraMap ℝ ℂ)) := by
          rw [show F'.map (algebraMap ℝ ℂ) =
              MvPolynomial.rename e.symm (F.map (algebraMap ℝ ℂ)) from
            MvPolynomial.map_rename _ _ _]
          exact (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℂ e.symm).toMulEquiv).mpr hFC
        have hF'_deriv : ∀ r : Fin 4, MvPolynomial.pderiv r F' ≠ 0 := by
          intro r hr
          have hren : MvPolynomial.pderiv r F' =
              MvPolynomial.rename e.symm (MvPolynomial.pderiv (e r) F) := by
            rw [← MvPolynomial.pderiv_rename e.symm.injective (e r) F]
            simp [F']
          rw [hren] at hr
          exact hderiv (e r) ((MvPolynomial.renameEquiv ℝ e.symm).injective (by simpa using hr))
        have hF'_ndvd : ¬ (F' ∣ additiveRatioPDE (0 : Fin 4) 1 2 3 F') := by
          rintro ⟨q, hq⟩
          apply hndvd
          have he0 : e 0 = i₀ := rfl
          have he1 : e 1 = i₁ := rfl
          have he2 : e 2 = i₂ := rfl
          have he3 : e 3 = i₃ := rfl
          have hren_pde : MvPolynomial.rename e (additiveRatioPDE (0 : Fin 4) 1 2 3 F') =
              additiveRatioPDE i₀ i₁ i₂ i₃ F := by
            rw [rename_additiveRatioPDE e 0 1 2 3 F', he0, he1, he2, he3]
            congr 1
            simp [F']
          refine ⟨MvPolynomial.rename e q, ?_⟩
          rw [← hren_pde, hq, map_mul]
          congr 1
          simp [F']
        have hgrid' := hfv F' hF'_deg hF'C_irr hF'_deriv hF'_ndvd
        have hset_eq : {x : Fin 4 → ℝ | MvPolynomial.eval x F' = 0} =
            (fun x : Fin 4 → ℝ ↦ x ∘ e.symm) ⁻¹'
              {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} := by
          ext x
          simp [F', MvPolynomial.eval_rename]
        rw [hset_eq] at hgrid'
        exact ((hasCartesianGridBound_preimage_comp_equiv e.symm).mp hgrid').mono hc_fv
  · exact (hasSemialgebraicGridBound_of_not_irreducible_map d hdeg hF hFC).mono hc_cop

section SlicingReduction

/-- Specializing complementary variables to constants does not increase total degree. -/
private lemma totalDegree_aeval_sumElim_le {m : ℕ} (a : Fin m → ℝ)
    (G : MvPolynomial (Fin 4 ⊕ Fin m) ℝ) :
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G).totalDegree ≤
      G.totalDegree := by
  classical
  let φ : MvPolynomial (Fin 4 ⊕ Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))
  have hmon (μ : Fin 4 ⊕ Fin m →₀ ℕ) (r : ℝ) :
      (φ (MvPolynomial.monomial μ r)).totalDegree ≤ ∑ idx ∈ μ.support, μ idx := by
    rw [MvPolynomial.aeval_monomial]
    calc
      (MvPolynomial.C r * ∏ idx ∈ μ.support,
          (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a) idx) ^ μ idx).totalDegree
        ≤ (MvPolynomial.C r).totalDegree +
            (∏ idx ∈ μ.support,
              (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a) idx) ^ μ idx).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (∏ idx ∈ μ.support,
            (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a) idx) ^ μ idx).totalDegree := by
          simp
      _ ≤ ∑ idx ∈ μ.support,
            ((Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a) idx) ^ μ idx).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ idx ∈ μ.support, μ idx := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          cases idx with
          | inl i =>
            calc ((MvPolynomial.X i : MvPolynomial (Fin 4) ℝ) ^ μ (Sum.inl i)).totalDegree
                ≤ μ (Sum.inl i) * (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ = μ (Sum.inl i) := by simp
          | inr j =>
            simp only [Sum.elim_inr, Function.comp_apply, ← map_pow, MvPolynomial.totalDegree_C]
            exact Nat.zero_le _
  conv_lhs => rw [G.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro μ hμ
  exact (hmon μ (G.coeff μ)).trans (MvPolynomial.le_totalDegree hμ)

/-- Total degree of a multiset product of nonzero polynomials is the sum of their total degrees. -/
private lemma totalDegree_multiset_prod_of_ne_zero {σ : Type*}
    (S : Multiset (MvPolynomial σ ℝ)) (hS : ∀ p ∈ S, p ≠ 0) :
    S.prod.totalDegree = (S.map MvPolynomial.totalDegree).sum := by
  induction S using Multiset.induction with
  | empty => simp
  | @cons p S ih =>
    have hp : p ≠ 0 := hS p (Multiset.mem_cons_self p S)
    have hS' : ∀ q ∈ S, q ≠ 0 := fun q hq ↦ hS q (Multiset.mem_cons_of_mem hq)
    have hprod_nz : S.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hS' 0 h0 rfl
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hp hprod_nz,
      Multiset.map_cons, Multiset.sum_cons, ih hS']

/-- The number of prime factors of a polynomial (with multiplicity) is bounded by its total
degree. -/
private lemma card_prime_factors_le_totalDegree {σ : Type*}
    {p : MvPolynomial σ ℝ} {nf : Multiset (MvPolynomial σ ℝ)}
    (hnf : ∀ q ∈ nf, Prime q) (hass : Associated nf.prod p) :
    nf.card ≤ p.totalDegree := by
  classical
  have hnf_nz : ∀ q ∈ nf, q ≠ 0 := fun q hq ↦ (hnf q hq).ne_zero
  have hnf_pos : ∀ q ∈ nf, 1 ≤ q.totalDegree := fun q hq ↦ by
    have hq_irr := (hnf q hq).irreducible
    by_contra hlt
    have hdeg0 : q.totalDegree = 0 := by omega
    exact hq_irr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hq_irr.ne_zero).mpr hdeg0)
  obtain ⟨u, hu⟩ := hass
  have hprod_nz : nf.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hnf_nz 0 h0 rfl
  have hu_nz : (u : MvPolynomial σ ℝ) ≠ 0 := u.ne_zero
  have hdeg_eq : p.totalDegree = nf.prod.totalDegree + (u : MvPolynomial σ ℝ).totalDegree := by
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hprod_nz hu_nz]
  have hcard_le : nf.card ≤ (nf.map MvPolynomial.totalDegree).sum := by
    calc nf.card = (nf.map fun _ ↦ 1).sum := by simp
      _ ≤ (nf.map MvPolynomial.totalDegree).sum := by
        clear hdeg_eq hu hprod_nz hu_nz hnf_nz hnf p u
        induction nf using Multiset.induction with
        | empty => simp
        | @cons q S ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
          exact Nat.add_le_add (hnf_pos q (Multiset.mem_cons_self q S))
            (ih fun r hr ↦ hnf_pos r (Multiset.mem_cons_of_mem hr))
  rw [hdeg_eq, totalDegree_multiset_prod_of_ne_zero nf hnf_nz]
  omega

/-- Every point in the zero locus of a polynomial `p` lies in the zero locus of some factor from
any multiset whose product is associated to `p`. -/
private lemma exists_mem_factors_eval_eq_zero {σ : Type*}
    {nf : Multiset (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    (hass : Associated nf.prod p) {x : σ → ℝ} (hx : MvPolynomial.eval x p = 0) :
    ∃ q ∈ nf, MvPolynomial.eval x q = 0 := by
  classical
  obtain ⟨u, hu⟩ := hass
  have hu_deg0 : (u : MvPolynomial σ ℝ).totalDegree = 0 :=
    (MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit
  have hu_eq_C : (u : MvPolynomial σ ℝ) = MvPolynomial.C ((u : MvPolynomial σ ℝ).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg0
  have hu_eval_nz : MvPolynomial.eval x (u : MvPolynomial σ ℝ) ≠ 0 := by
    rw [hu_eq_C, MvPolynomial.eval_C]
    intro hc0
    exact u.ne_zero (by rw [hu_eq_C, hc0, map_zero])
  have hprod0 : MvPolynomial.eval x nf.prod = 0 := by
    rw [← hu, map_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_right hu_eval_nz
  have hmap_prod : (nf.map (MvPolynomial.eval x)).prod = 0 := by
    simpa [map_multiset_prod] using hprod0
  obtain ⟨q, hq_mem, hq_eval⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hmap_prod)
  exact ⟨q, hq_mem, hq_eval⟩

/-- A bad-slice subset `{x ∈ M | eval (x ∘ e ∘ inr) h = 0}` of a semialgebraic set with
finite-to-one coordinate projections has semialgebraic dimension at most `s - 2`. -/
private lemma semialgebraicDim_badSlice_le {s m : ℕ} (_hs : 4 ≤ s)
    (e : Fin 4 ⊕ Fin m ≃ Fin s) {M : Set (Fin s → ℝ)}
    (hM_sa : IsSemialgebraic M) (hM_proj : HasFiniteToOneCoordProj s M)
    {h : MvPolynomial (Fin m) ℝ} (hh : h ≠ 0) :
    semialgebraicDim {x ∈ M | MvPolynomial.eval (x ∘ e ∘ Sum.inr) h = 0} ≤
      ((s - 2 : ℕ) : WithBot ℕ∞) := by
  have hm_eq : 4 + m = s := by
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_sum] using hcard
  let Mbad : Set (Fin s → ℝ) := {x ∈ M | MvPolynomial.eval (x ∘ e ∘ Sum.inr) h = 0}
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hdeg0 : h.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff]
      intro μ _ k
      exact Fin.elim0 k
    have hc : h = MvPolynomial.C (h.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_nz : h.coeff 0 ≠ 0 := fun h0 ↦ hh (by rw [hc, h0, map_zero])
    have hempty : Mbad = ∅ := by
      ext x
      simp only [Mbad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      rw [hc, MvPolynomial.eval_C]
      exact hc_nz
    rw [show Mbad = {x ∈ M | MvPolynomial.eval (x ∘ e ∘ Sum.inr) h = 0} from rfl] at hempty
    rw [hempty, TauCeti.semialgebraicDim_empty]
    exact bot_le
  · let ι_tail : Fin m → Fin s := fun j ↦ e (Sum.inr j)
    have hMbad_sa : IsSemialgebraic Mbad := by
      have heq : Mbad = M ∩ (fun x : Fin s → ℝ ↦ x ∘ ι_tail) ⁻¹'
          {a : Fin m → ℝ | MvPolynomial.eval a h = 0} := rfl
      rw [heq]
      exact hM_sa.inter ((TauCeti.isSemialgebraic_eval_eq_zero h).preimage_comp ι_tail)
    -- Drop the single coordinate `e (Sum.inl 0)`, mapping into `ℝ^(3 + m)`.
    let drop : Fin (3 + m) → Fin s := fun k ↦
      Fin.addCases (fun i : Fin 3 ↦ e (Sum.inl i.succ)) (fun j : Fin m ↦ e (Sum.inr j)) k
    have hdrop_fin : ∀ y : Fin (3 + m) → ℝ, {x ∈ Mbad | x ∘ drop = y}.Finite := by
      intro y
      by_cases hne : {x ∈ Mbad | x ∘ drop = y}.Nonempty
      · obtain ⟨x₀, -, hx₀y⟩ := hne
        refine (hM_proj (e (Sum.inl 0)) x₀).subset ?_
        rintro x ⟨hxMbad, hxy⟩
        refine ⟨hxMbad.1, fun r hr ↦ ?_⟩
        obtain ⟨idx, rfl⟩ := e.surjective r
        cases idx with
        | inl i =>
          revert hr
          refine Fin.cases (fun hr0 ↦ absurd rfl hr0) (fun i' _ ↦ ?_) i
          have h1 := congrFun hxy (Fin.castAdd m i')
          have h2 := congrFun hx₀y (Fin.castAdd m i')
          simpa [drop] using h1.trans h2.symm
        | inr j =>
          have h1 := congrFun hxy (Fin.natAdd 3 j)
          have h2 := congrFun hx₀y (Fin.natAdd 3 j)
          simpa [drop] using h1.trans h2.symm
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact Set.finite_empty
    have hdim_eq : semialgebraicDim ((fun x : Fin s → ℝ ↦ x ∘ drop) '' Mbad) =
        semialgebraicDim Mbad :=
      hMbad_sa.semialgebraicDim_image_comp_of_finite drop hdrop_fin
    let Zh : Set (Fin m → ℝ) := {a : Fin m → ℝ | MvPolynomial.eval a h = 0}
    have himg_sub : (fun x : Fin s → ℝ ↦ x ∘ drop) '' Mbad ⊆
        Fin.appendEquiv 3 m '' ((Set.univ : Set (Fin 3 → ℝ)) ×ˢ Zh) := by
      rintro _ ⟨x, hxMbad, rfl⟩
      refine ⟨(fun i : Fin 3 ↦ x (e (Sum.inl i.succ)), x ∘ ι_tail),
        ⟨Set.mem_univ _, hxMbad.2⟩, ?_⟩
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [Fin.appendEquiv, drop]
      · simp [Fin.appendEquiv, drop, ι_tail]
    have hprod_dim :
        semialgebraicDim (Fin.appendEquiv 3 m '' ((Set.univ : Set (Fin 3 → ℝ)) ×ˢ Zh)) ≤
          ((s - 2 : ℕ) : WithBot ℕ∞) := by
      rw [TauCeti.isSemialgebraic_univ.semialgebraicDim_image_appendEquiv_prod
        (TauCeti.isSemialgebraic_eval_eq_zero h), TauCeti.semialgebraicDim_univ]
      have hZh : semialgebraicDim Zh ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
        semialgebraicDim_eval_eq_zero_le_pred hm_pos hh
      calc ((3 : ℕ) : WithBot ℕ∞) + semialgebraicDim Zh
          ≤ ((3 : ℕ) : WithBot ℕ∞) + ((m - 1 : ℕ) : WithBot ℕ∞) := add_le_add le_rfl hZh
        _ = ((3 + (m - 1) : ℕ) : WithBot ℕ∞) := by norm_cast
        _ ≤ ((s - 2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast (by omega : 3 + (m - 1) ≤ s - 2)
    rw [← hdim_eq]
    exact (TauCeti.semialgebraicDim_mono himg_sub).trans hprod_dim

/-- **Good-slice grid bound via Raz–Sharir–de Zeeuw (2018).** If $M \subseteq \{F = 0\} \subseteq
\mathbb{R}^s$ ($s \ge 4$) and $F$ is an irreducible polynomial with all partial derivatives nonzero
failing divisibility of `additiveRatioPDE i₀ i₁ i₂ i₃ F`, then `M` satisfies
`HasCartesianGridBound s M ((s : ℝ) - 4 / 3) c` for some `c > 0`. -/
private theorem exists_hasSemialgebraicGridBound_of_not_dvd_additiveRatioPDE
    {s : ℕ} (hs : 4 ≤ s) {M : Set (Fin s → ℝ)}
    (hM_sa : IsSemialgebraic M) (hM_proj : HasFiniteToOneCoordProj s M)
    {i₀ i₁ i₂ i₃ : Fin s}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {F : MvPolynomial (Fin s) ℝ} (hF : Irreducible F)
    (hFM : ∀ x ∈ M, MvPolynomial.eval x F = 0)
    (hderiv : ∀ r : Fin s, MvPolynomial.pderiv r F ≠ 0)
    (hndvd : ¬ (F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F)) :
    ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s M ((s : ℝ) - 4 / 3) c := by
  classical
  obtain ⟨m, e, h, hh_nz, -, -, -, -, hgood⟩ :=
    exists_badSlice_poly_of_not_dvd_additiveRatioPDE h01 h02 h03 h12 h13 h23 hF hderiv hndvd
  have hm_eq : 4 + m = s := by
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_sum] using hcard
  let Mbad : Set (Fin s → ℝ) := {x ∈ M | MvPolynomial.eval (x ∘ e ∘ Sum.inr) h = 0}
  let Mgood : Set (Fin s → ℝ) := {x ∈ M | MvPolynomial.eval (x ∘ e ∘ Sum.inr) h ≠ 0}
  have hM_union : M = Mbad ∪ Mgood := by
    ext x
    simp only [Mbad, Mgood, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx : MvPolynomial.eval (x ∘ e ∘ Sum.inr) h = 0 <;> simp [hx]
  have hMbad_sa : IsSemialgebraic Mbad := by
    have heq : Mbad = M ∩ (fun x : Fin s → ℝ ↦ x ∘ (fun j ↦ e (Sum.inr j))) ⁻¹'
        {a : Fin m → ℝ | MvPolynomial.eval a h = 0} := rfl
    rw [heq]
    exact hM_sa.inter ((TauCeti.isSemialgebraic_eval_eq_zero h).preimage_comp _)
  obtain ⟨c_bad, hc_bad_pos, hgrid_bad⟩ :=
    exists_hasSemialgebraicGridBound_of_semialgebraicDim_le (by omega : 2 ≤ s) hMbad_sa
      (semialgebraicDim_badSlice_le hs e hM_sa hM_proj hh_nz)
  let d := F.totalDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hdeg0 : F.totalDegree = 0 := by omega
    exact hF.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hF.ne_zero).mpr hdeg0)
  obtain ⟨c₀, hc₀_pos, hrsdz⟩ := raz_sharir_de_zeeuw_elekes_szabo_four d
  have hgrid_good : HasCartesianGridBound s Mgood ((s : ℝ) - 4 / 3) ((d : ℝ) * c₀) := by
    intro n S P hS hP_grid hP_good
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hS0 : S ⟨0, by omega⟩ = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS ⟨0, by omega⟩))
      have hP0 : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Finset.notMem_empty _ (hS0 ▸ Fintype.mem_piFinset.mp (hP_grid hx) ⟨0, by omega⟩)
      rw [hP0, Finset.card_empty, Nat.cast_zero]
      positivity
    · let S_tail : Fin m → Finset ℝ := fun j ↦ S (e (Sum.inr j))
      let S_head : Fin 4 → Finset ℝ := fun i ↦ S (e (Sum.inl i))
      let tailProj : (Fin s → ℝ) → (Fin m → ℝ) := fun x ↦ x ∘ e ∘ Sum.inr
      let headProj : (Fin s → ℝ) → (Fin 4 → ℝ) := fun x ↦ x ∘ e ∘ Sum.inl
      let T : Finset (Fin m → ℝ) := Fintype.piFinset S_tail
      have hmaps : ∀ x ∈ P, tailProj x ∈ T := by
        intro x hx
        rw [Fintype.mem_piFinset]
        intro j
        exact Fintype.mem_piFinset.mp (hP_grid hx) (e (Sum.inr j))
      have hcard_sum : P.card = ∑ a ∈ T, (P.filter fun x ↦ tailProj x = a).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfiber_bound : ∀ a ∈ T,
          ((P.filter fun x ↦ tailProj x = a).card : ℝ) ≤
            (d : ℝ) * c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by
        intro a _
        let Pa : Finset (Fin s → ℝ) := P.filter fun x ↦ tailProj x = a
        by_cases hPa_empty : Pa = ∅
        · change (Pa.card : ℝ) ≤ _
          rw [hPa_empty, Finset.card_empty, Nat.cast_zero]
          positivity
        · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hPa_empty
          have hx₀_mem : x₀ ∈ P := (Finset.mem_filter.mp hx₀).1
          have hx₀_tail : tailProj x₀ = a := (Finset.mem_filter.mp hx₀).2
          have ha_good : MvPolynomial.eval a h ≠ 0 := by
            rw [← hx₀_tail]
            exact (hP_good hx₀_mem).2
          obtain ⟨hGa_nz, hGa_factors⟩ := hgood a ha_good
          let G : MvPolynomial (Fin 4 ⊕ Fin m) ℝ := MvPolynomial.rename e.symm F
          let Ga : MvPolynomial (Fin 4) ℝ :=
            MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) G
          let Pa4 : Finset (Fin 4 → ℝ) := Pa.image headProj
          have hPa_card_eq : Pa.card = Pa4.card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro x₁ hx₁ x₂ hx₂ hhead
            have ht₁ : tailProj x₁ = a := (Finset.mem_filter.mp hx₁).2
            have ht₂ : tailProj x₂ = a := (Finset.mem_filter.mp hx₂).2
            ext k
            obtain ⟨idx, rfl⟩ := e.surjective k
            cases idx with
            | inl i => exact congrFun hhead i
            | inr j => exact (congrFun ht₁ j).trans (congrFun ht₂ j).symm
          have hPa4_grid : Pa4 ⊆ Fintype.piFinset S_head := by
            intro y hy
            obtain ⟨x, hxPa, rfl⟩ := Finset.mem_image.mp hy
            rw [Fintype.mem_piFinset]
            intro i
            exact Fintype.mem_piFinset.mp (hP_grid (Finset.mem_filter.mp hxPa).1) (e (Sum.inl i))
          have hPa4_Ga : ∀ y ∈ Pa4, MvPolynomial.eval y Ga = 0 := by
            intro y hy
            obtain ⟨x, hxPa, rfl⟩ := Finset.mem_image.mp hy
            have hxM : x ∈ M := (hP_good (Finset.mem_filter.mp hxPa).1).1
            have hxt : tailProj x = a := (Finset.mem_filter.mp hxPa).2
            have heval_Ga : MvPolynomial.eval (headProj x) Ga = MvPolynomial.eval x F := by
              dsimp only [Ga, G]
              have hfun : (fun idx : Fin 4 ⊕ Fin m ↦
                  MvPolynomial.aeval (headProj x)
                    (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a) idx)) = x ∘ e := by
                funext idx
                cases idx with
                | inl i => simp [headProj]
                | inr j =>
                  have hj := congrFun hxt j
                  simpa [tailProj] using hj.symm
              change MvPolynomial.aeval (headProj x)
                (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))
                  (MvPolynomial.rename e.symm F)) = MvPolynomial.eval x F
              rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def,
                MvPolynomial.eval₂_rename]
              have hcomp : ((fun idx ↦ MvPolynomial.aeval (headProj x)
                  (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a) idx)) ∘ e.symm) = x := by
                rw [hfun]; ext k; simp
              rw [hcomp]
              rfl
            rw [heval_Ga]
            exact hFM x hxM
          obtain ⟨nf, hnf_prime, hass⟩ :=
            UniqueFactorizationMonoid.exists_prime_factors Ga hGa_nz
          have hPa4_sub : Pa4 ⊆ nf.toFinset.biUnion
              (fun g ↦ Pa4.filter fun y ↦ MvPolynomial.eval y g = 0) := by
            intro y hy
            obtain ⟨g, hg_mem, hg_eval⟩ :=
              exists_mem_factors_eval_eq_zero hass (hPa4_Ga y hy)
            exact Finset.mem_biUnion.mpr
              ⟨g, Multiset.mem_toFinset.mpr hg_mem, Finset.mem_filter.mpr ⟨hy, hg_eval⟩⟩
          have hG_deg : G.totalDegree ≤ d := by
            simpa [G, d] using MvPolynomial.totalDegree_rename_le e.symm F
          have hGa_deg : Ga.totalDegree ≤ d :=
            (totalDegree_aeval_sumElim_le a G).trans hG_deg
          have hnf_card : (nf.toFinset.card : ℝ) ≤ (d : ℝ) := by
            have h1 : nf.toFinset.card ≤ nf.card := Multiset.toFinset_card_le nf
            have h2 : nf.card ≤ Ga.totalDegree :=
              card_prime_factors_le_totalDegree hnf_prime hass
            exact_mod_cast (h1.trans (h2.trans hGa_deg))
          have hPa4_card_le : (Pa4.card : ℝ) ≤
              ∑ g ∈ nf.toFinset, ((Pa4.filter fun y ↦ MvPolynomial.eval y g = 0).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hPa4_sub).trans Finset.card_biUnion_le
          have hterm_le : ∀ g ∈ nf.toFinset,
              ((Pa4.filter fun y ↦ MvPolynomial.eval y g = 0).card : ℝ) ≤
                c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by
            intro g hg_fin
            have hg_mem : g ∈ nf := Multiset.mem_toFinset.mp hg_fin
            have hg_irr : Irreducible g := (hnf_prime g hg_mem).irreducible
            have hg_dvd : g ∣ Ga := by
              obtain ⟨u, hu⟩ := hass
              exact (Multiset.dvd_prod hg_mem).trans ⟨(u : MvPolynomial (Fin 4) ℝ), hu.symm⟩
            obtain ⟨q, hq⟩ := hg_dvd
            have hq_nz : q ≠ 0 := fun h0 ↦ hGa_nz (by change Ga = 0; rw [hq, h0, mul_zero])
            have hg_deg : g.totalDegree ≤ d := by
              have hle : g.totalDegree ≤ Ga.totalDegree := by
                rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hg_irr.ne_zero hq_nz]
                exact Nat.le_add_right _ _
              exact hle.trans hGa_deg
            obtain ⟨hg_deriv, hg_not_rep⟩ := hGa_factors g hg_irr ⟨q, hq⟩
            exact hrsdz g hg_deg hg_irr hg_deriv hg_not_rep n S_head
              (Pa4.filter fun y ↦ MvPolynomial.eval y g = 0)
              (fun i ↦ hS (e (Sum.inl i)))
              ((Finset.filter_subset _ _).trans hPa4_grid)
              (fun y hy ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2)
          rw [hPa_card_eq]
          calc (Pa4.card : ℝ)
              ≤ ∑ g ∈ nf.toFinset, ((Pa4.filter fun y ↦ MvPolynomial.eval y g = 0).card : ℝ) :=
                hPa4_card_le
            _ ≤ ∑ _g ∈ nf.toFinset, (c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) :=
                Finset.sum_le_sum hterm_le
            _ = (nf.toFinset.card : ℝ) * (c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) := by
                simp
            _ ≤ (d : ℝ) * (c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) := by
                gcongr
            _ = (d : ℝ) * c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by ring
      have hT_card : (T.card : ℝ) ≤ (n : ℝ) ^ (m : ℝ) := by
        have h1 : T.card ≤ n ^ m := by
          rw [Fintype.card_piFinset]
          calc ∏ j : Fin m, (S_tail j).card
              ≤ ∏ _j : Fin m, n := Finset.prod_le_prod fun j _ ↦ hS (e (Sum.inr j))
            _ = n ^ m := by simp
        rw [Real.rpow_natCast]
        exact_mod_cast h1
      have hrpow_mul : (n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ ((4 : ℝ) - 4 / 3) =
          (n : ℝ) ^ ((s : ℝ) - 4 / 3) := by
        rw [← Real.rpow_add (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
        congr 1
        have hms : (4 : ℝ) + (m : ℝ) = (s : ℝ) := by exact_mod_cast hm_eq
        linarith
      calc (P.card : ℝ)
          = ∑ a ∈ T, ((P.filter fun x ↦ tailProj x = a).card : ℝ) := by
            exact_mod_cast hcard_sum
        _ ≤ ∑ _a ∈ T, ((d : ℝ) * c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) :=
            Finset.sum_le_sum hfiber_bound
        _ = (T.card : ℝ) * ((d : ℝ) * c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) := by simp
        _ ≤ (n : ℝ) ^ (m : ℝ) * ((d : ℝ) * c₀ * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) := by
            gcongr
        _ = (d : ℝ) * c₀ * ((n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ ((4 : ℝ) - 4 / 3)) := by ring
        _ = (d : ℝ) * c₀ * (n : ℝ) ^ ((s : ℝ) - 4 / 3) := by rw [hrpow_mul]
  refine ⟨c_bad + (d : ℝ) * c₀, by positivity, ?_⟩
  rw [hM_union]
  exact hgrid_bad.union hgrid_good

/-- A CAD cell in `ℝ^n` of full semialgebraic dimension `n` is open. -/
private lemma isOpen_of_mem_isCAD_of_semialgebraicDim_eq {n : ℕ}
    {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞)
    (hdim : semialgebraicDim E = (n : WithBot ℕ∞)) : IsOpen E := by
  obtain ⟨d, ι, hι_inj, hopenEmb⟩ := h𝒞.exists_injective_isOpenEmbedding_comp hE
  have hne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, TauCeti.semialgebraicDim_empty] at hdim
    exact WithBot.bot_ne_coe hdim
  have hd_eq : d = n := by
    have h1 := TauCeti.semialgebraicDim_eq_of_isOpenEmbedding hne hopenEmb
    rw [hdim] at h1
    exact_mod_cast h1.symm
  subst hd_eq
  let e : Fin d ≃ Fin d := Equiv.ofBijective ι (Finite.injective_iff_bijective.mp hι_inj)
  let hHomeo : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e
  have hcomp_eq : (fun x : E ↦ x.1) = hHomeo ∘ (fun x : E ↦ x.1 ∘ ι) := by
    funext x
    ext k
    obtain ⟨i, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, hHomeo]
    rw [Homeomorph.piCongrLeft_apply_apply]
    rfl
  have hval_open : Topology.IsOpenEmbedding (Subtype.val : E → Fin d → ℝ) := by
    rw [show (Subtype.val : E → Fin d → ℝ) = fun x : E ↦ x.1 from rfl, hcomp_eq]
    exact hHomeo.isOpenEmbedding.comp hopenEmb
  simpa using hval_open.isOpen_range

/-- Two distinct full-codimension-one cells of a CAD in `ℝ^(m + 1)` with finite `Fin.tail` fibers
do not accumulate onto one another. -/
private lemma disjoint_closure_of_mem_isCAD_dim_eq {m : ℕ}
    {𝒞 : Set (Set (Fin (m + 1) → ℝ))} (h𝒞 : IsCAD (m + 1) 𝒞)
    {E₁ E₂ : Set (Fin (m + 1) → ℝ)} (hE₁ : E₁ ∈ 𝒞) (hE₂ : E₂ ∈ 𝒞) (hne : E₁ ≠ E₂)
    (hfin₁ : ∀ y : Fin m → ℝ, {t : ℝ | Fin.cons t y ∈ E₁}.Finite)
    (hfin₂ : ∀ y : Fin m → ℝ, {t : ℝ | Fin.cons t y ∈ E₂}.Finite)
    (hdim₁ : semialgebraicDim E₁ = (m : WithBot ℕ∞))
    (hdim₂ : semialgebraicDim E₂ = (m : WithBot ℕ∞)) :
    Disjoint E₁ (closure E₂) := by
  have hdisj : Disjoint E₁ E₂ := h𝒞.isPartition.pairwiseDisjoint hE₁ hE₂ hne
  have hB₁_dim : semialgebraicDim (Fin.tail '' E₁) = (m : WithBot ℕ∞) := by
    rw [(h𝒞.isSemialgebraic hE₁).semialgebraicDim_image_tail_of_finite hfin₁, hdim₁]
  have hB₂_dim : semialgebraicDim (Fin.tail '' E₂) = (m : WithBot ℕ∞) := by
    rw [(h𝒞.isSemialgebraic hE₂).semialgebraicDim_image_tail_of_finite hfin₂, hdim₂]
  have hB₁_open : IsOpen (Fin.tail '' E₁) :=
    isOpen_of_mem_isCAD_of_semialgebraicDim_eq h𝒞.image_tail (Set.mem_image_of_mem _ hE₁) hB₁_dim
  have hB₂_open : IsOpen (Fin.tail '' E₂) :=
    isOpen_of_mem_isCAD_of_semialgebraicDim_eq h𝒞.image_tail (Set.mem_image_of_mem _ hE₂) hB₂_dim
  rcases h𝒞.image_tail_eq_or_disjoint hE₁ hE₂ with heq_base | hdisj_base
  · obtain ⟨g₂, hg₂_cont, hg₂_mem⟩ := h𝒞.exists_continuous_cons_mem hE₂
    have hinj₂ : Set.InjOn Fin.tail E₂ := h𝒞.injOn_tail_of_finite hE₂ hfin₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂cl
    have hx_tail : Fin.tail x ∈ Fin.tail '' E₂ := heq_base ▸ Set.mem_image_of_mem Fin.tail hx₁
    have hEq_at_x : x 0 = g₂ ⟨Fin.tail x, hx_tail⟩ := by
      by_contra hne_val
      let ε : ℝ := |x 0 - g₂ ⟨Fin.tail x, hx_tail⟩| / 2
      have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne_val))
      let f_sub : (Fin.tail '' E₂) → ℝ := g₂
      have hpre_open : IsOpen (f_sub ⁻¹' Metric.ball (g₂ ⟨Fin.tail x, hx_tail⟩) ε) :=
        Metric.isOpen_ball.preimage hg₂_cont
      obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hpre_open
      let W : Set (Fin (m + 1) → ℝ) :=
        (fun z : Fin (m + 1) → ℝ ↦ z 0) ⁻¹' Metric.ball (x 0) ε ∩
          Fin.tail ⁻¹' (Fin.tail '' E₂ ∩ U₀)
      have hW_open : IsOpen W :=
        (Metric.isOpen_ball.preimage (continuous_apply 0)).inter
          ((hB₂_open.inter hU₀_open).preimage (continuous_pi fun i ↦ continuous_apply i.succ))
      have hxW : x ∈ W := by
        refine ⟨Metric.mem_ball_self hε, hx_tail, ?_⟩
        have hmem : (⟨Fin.tail x, hx_tail⟩ : Fin.tail '' E₂) ∈
            Subtype.val ⁻¹' U₀ := by
          rw [hU₀_eq]
          exact Metric.mem_ball_self hε
        exact hmem
      obtain ⟨z, hzW, hzE₂⟩ := mem_closure_iff.mp hx₂cl W hW_open hxW
      have hz_tail : Fin.tail z ∈ Fin.tail '' E₂ := hzW.2.1
      have hz_eq : z = Fin.cons (g₂ ⟨Fin.tail z, hz_tail⟩) (Fin.tail z) :=
        hinj₂ hzE₂ (hg₂_mem ⟨Fin.tail z, hz_tail⟩)
          (Fin.tail_cons (g₂ ⟨Fin.tail z, hz_tail⟩) (Fin.tail z)).symm
      have hz0_eq : z 0 = g₂ ⟨Fin.tail z, hz_tail⟩ := by
        simpa using congrFun hz_eq 0
      have hd1 : dist (z 0) (x 0) < ε := hzW.1
      have hd2 : dist (g₂ ⟨Fin.tail z, hz_tail⟩) (g₂ ⟨Fin.tail x, hx_tail⟩) < ε := by
        have hmem : (⟨Fin.tail z, hz_tail⟩ : Fin.tail '' E₂) ∈ Subtype.val ⁻¹' U₀ := hzW.2.2
        rw [hU₀_eq] at hmem
        exact hmem
      rw [hz0_eq] at hd1
      have htri : dist (x 0) (g₂ ⟨Fin.tail x, hx_tail⟩) < 2 * ε := by
        calc dist (x 0) (g₂ ⟨Fin.tail x, hx_tail⟩)
            ≤ dist (x 0) (g₂ ⟨Fin.tail z, hz_tail⟩) +
                dist (g₂ ⟨Fin.tail z, hz_tail⟩) (g₂ ⟨Fin.tail x, hx_tail⟩) := dist_triangle _ _ _
          _ = dist (g₂ ⟨Fin.tail z, hz_tail⟩) (x 0) +
                dist (g₂ ⟨Fin.tail z, hz_tail⟩) (g₂ ⟨Fin.tail x, hx_tail⟩) := by rw [dist_comm]
          _ < ε + ε := add_lt_add hd1 hd2
          _ = 2 * ε := by ring
      rw [Real.dist_eq] at htri
      dsimp only [ε] at htri
      linarith
    have hxE₂ : x ∈ E₂ := by
      have hcons : Fin.cons (g₂ ⟨Fin.tail x, hx_tail⟩) (Fin.tail x) = x := by
        rw [← hEq_at_x, Fin.cons_self_tail]
      rw [← hcons]
      exact hg₂_mem ⟨Fin.tail x, hx_tail⟩
    exact Set.disjoint_left.mp hdisj hx₁ hxE₂
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂cl
    let W : Set (Fin (m + 1) → ℝ) := Fin.tail ⁻¹' (Fin.tail '' E₁)
    have hW_open : IsOpen W := hB₁_open.preimage (continuous_pi fun i ↦ continuous_apply i.succ)
    have hxW : x ∈ W := Set.mem_image_of_mem Fin.tail hx₁
    obtain ⟨z, hzW, hzE₂⟩ := mem_closure_iff.mp hx₂cl W hW_open hxW
    exact Set.disjoint_left.mp hdisj_base hzW (Set.mem_image_of_mem Fin.tail hzE₂)

/-- For a CAD-based Nash partition of `Q ⊆ ℝ^(m + 1)` with finite-to-one `m`-coordinate
projections, every `m`-dimensional cell `M i` has a nonempty relatively open subset
`M i ∩ (closure (⋃_{j ≠ i} M j))ᶜ` isolated from all other cells. -/
private lemma exists_isolated_open_subset_of_cad_nash
    {m k : ℕ} {𝒞 : Set (Set (Fin (m + 1) → ℝ))} (h𝒞 : IsCAD (m + 1) 𝒞)
    {d : Fin k → ℕ} {M : Fin k → Set (Fin (m + 1) → ℝ)}
    (hM_mem : ∀ j : Fin k, M j ∈ 𝒞)
    (hM_inj : Function.Injective M)
    (hM_nash : ∀ j : Fin k, IsNashSubmanifold (d j) (M j))
    (hproj : HasFiniteToOneCoordProj (m + 1) (⋃ j : Fin k, M j))
    (hd_le : ∀ j : Fin k, d j ≤ m)
    (i : Fin k) (hdi : d i = m) :
    let U : Set (Fin (m + 1) → ℝ) := (closure (⋃ j ∈ Finset.univ.erase i, M j))ᶜ
    IsOpen U ∧ (M i ∩ U).Nonempty ∧
      (∀ x ∈ U, x ∈ (⋃ j : Fin k, M j) ↔ x ∈ M i ∩ U) := by
  let R : Set (Fin (m + 1) → ℝ) := ⋃ j ∈ Finset.univ.erase i, M j
  let U : Set (Fin (m + 1) → ℝ) := (closure R)ᶜ
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  have hfin_cell : ∀ j : Fin k, ∀ y : Fin m → ℝ, {t : ℝ | Fin.cons t y ∈ M j}.Finite := by
    intro j y
    have hfib := hproj 0 (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y)
    let f : ℝ → Fin (m + 1) → ℝ := fun t ↦ Fin.cons t y
    have hsub : f '' {t : ℝ | f t ∈ M j} ⊆
        {x ∈ ⋃ l : Fin k, M l |
          ∀ r : Fin (m + 1), r ≠ 0 → x r = Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y r} := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨Set.mem_iUnion.mpr ⟨j, ht⟩, fun r hr ↦ ?_⟩
      revert hr
      refine Fin.cases (fun hr0 ↦ absurd rfl hr0) (fun l _ ↦ by simp [f]) r
    have hinj : Function.Injective f := fun t₁ t₂ h ↦ by
      simpa [f] using congrFun h 0
    exact (hfib.subset hsub).of_finite_image hinj.injOn
  have hne : (M i ∩ U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : M i ⊆ closure R := by
      intro x hx
      by_contra hxc
      have : x ∈ M i ∩ U := ⟨hx, hxc⟩
      rw [hempty] at this
      exact this
    have hcl_eq : closure R = ⋃ j ∈ Finset.univ.erase i, closure (M j) :=
      Finset.closure_biUnion (Finset.univ.erase i) M
    have hMi_eq : M i = ⋃ j ∈ Finset.univ.erase i, (M i ∩ closure (M j)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        have hxcl := hsub hx
        rw [hcl_eq, Set.mem_iUnion₂] at hxcl
        obtain ⟨j, hj, hxj⟩ := hxcl
        exact ⟨j, hj, hx, hxj⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    have hdim_each : ∀ j ∈ Finset.univ.erase i,
        semialgebraicDim (M i ∩ closure (M j)) < (m : WithBot ℕ∞) := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hdj : d j = m
      · have hdisj_cl := disjoint_closure_of_mem_isCAD_dim_eq h𝒞 (hM_mem i) (hM_mem j)
          (fun h ↦ hji (hM_inj h.symm)) (hfin_cell i) (hfin_cell j)
          (by rw [(hM_nash i).semialgebraicDim_eq, hdi])
          (by rw [(hM_nash j).semialgebraicDim_eq, hdj])
        have hempty_ij : M i ∩ closure (M j) = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj_cl
        rw [hempty_ij, TauCeti.semialgebraicDim_empty]
        exact WithBot.bot_lt_coe _
      · have hdj_lt : d j < m := by have := hd_le j; omega
        calc semialgebraicDim (M i ∩ closure (M j))
            ≤ semialgebraicDim (closure (M j)) :=
              TauCeti.semialgebraicDim_mono Set.inter_subset_right
          _ = semialgebraicDim (M j) := (hM_nash j).isSemialgebraic.semialgebraicDim_closure
          _ = (d j : WithBot ℕ∞) := (hM_nash j).semialgebraicDim_eq
          _ < (m : WithBot ℕ∞) := by exact_mod_cast hdj_lt
    have hdim_biUnion : ∀ T : Finset (Fin k),
        (∀ j ∈ T, semialgebraicDim (M i ∩ closure (M j)) < (m : WithBot ℕ∞)) →
        semialgebraicDim (⋃ j ∈ T, (M i ∩ closure (M j))) < (m : WithBot ℕ∞) := by
      intro T hT
      classical
      induction T using Finset.induction with
      | empty =>
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          TauCeti.semialgebraicDim_empty]
        exact WithBot.bot_lt_coe _
      | @insert j T hjT ih =>
        rw [Finset.set_biUnion_insert]
        have hsa_j : IsSemialgebraic (M i ∩ closure (M j)) :=
          (hM_nash i).isSemialgebraic.inter (hM_nash j).isSemialgebraic.closure
        rw [hsa_j.semialgebraicDim_union]
        exact max_lt (hT j (Finset.mem_insert_self j T))
          (ih fun l hl ↦ hT l (Finset.mem_insert_of_mem hl))
    have hlt_Mi : semialgebraicDim (M i) < (m : WithBot ℕ∞) := by
      rw [hMi_eq]
      exact hdim_biUnion _ hdim_each
    rw [(hM_nash i).semialgebraicDim_eq, hdi] at hlt_Mi
    exact lt_irrefl _ hlt_Mi
  refine ⟨hU_open, hne, fun x hxU ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨j, hxj⟩
    by_cases hji : j = i
    · exact ⟨hji ▸ hxj, hxU⟩
    · exfalso
      apply hxU
      exact subset_closure (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        hxj⟩)
  · rintro ⟨hxi, _⟩
    exact ⟨i, hxi⟩

private lemma isNashDiffeomorphismOn_congr_dim {n k m : ℕ} {φ : (Fin k → ℝ) → Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hk : k = m)
    (hφ : IsNashDiffeomorphismOn k k φ (openCube k) M) :
    IsNashDiffeomorphismOn m m (fun u ↦ φ (u ∘ (finCongr hk.symm).symm)) (openCube m) M := by
  subst hk
  simpa using hφ

end SlicingReduction

/-- **Higher-Dimensional Semialgebraic Elekes–Szabó Dichotomy ($s \ge 4$).**
For every $s \ge 4$ and every semialgebraic subset $Q \subseteq \mathbb{R}^s$ whose
$(s - 1)$-coordinate projections are finite-to-one, exclusively either $Q$ satisfies the Cartesian
grid bound $|F| \le c n^{s - 4/3}$ for some $c > 0$, or $Q$ admits a local real-analytic additive
coordinate representation.

Proved from `PaperLib.RealAlgebraic.raz_sharir_de_zeeuw_elekes_szabo_four`
(Raz–Sharir–de Zeeuw 2018, *Israel J. Math.* 227(2), 663–690, Theorem 1.1) via open-cube Nash
CAD decomposition, CAD grid counting, irreducible defining polynomial extraction, real-analytic
Frobenius integrability, and Bézout polynomial slicing to four variables. -/
theorem semialgebraic_elekes_szabo_dichotomy
    {s : ℕ} (hs : 4 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : IsSemialgebraic Q)
    (hproj : HasFiniteToOneCoordProj s Q) :
    Xor (∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c)
      (HasAnalyticAdditiveCoordRep s Q) := by
  classical
  have hs2 : 2 ≤ s := by omega
  by_cases hrep : HasAnalyticAdditiveCoordRep s Q
  · exact Or.inr ⟨hrep, fun ⟨_, _, hgrid⟩ ↦
      not_and_hasCartesianGridBound_hasAnalyticAdditiveCoordRep hs2
        (by linarith : (s : ℝ) - 4 / 3 < (s : ℝ) - 1) ⟨hgrid, hrep⟩⟩
  · refine Or.inl ⟨?_, hrep⟩
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    -- Build an open-cube Nash CAD adapted to `Q`.
    obtain ⟨np, p, Ψ, hQ_eq_sign⟩ := hQ.exists_eq_setOf_sign_eval
    obtain ⟨𝒞, h𝒞, hnash, hp⟩ := exists_isCAD_nash_openCube (Finset.univ.image p)
    have hadapt : ∀ E ∈ 𝒞, E ⊆ Q ∨ Disjoint E Q := fun E hE ↦ by
      rw [hQ_eq_sign]
      exact TauCeti.subset_or_disjoint_setOf_sign (f := fun i x ↦ MvPolynomial.eval x (p i))
        (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE) Ψ
    let Qcells := {E ∈ 𝒞 | E ⊆ Q}
    have hfin : Qcells.Finite := h𝒞.finite.subset (Set.sep_subset _ _)
    let Fset : Finset (Set (Fin (m + 1) → ℝ)) := hfin.toFinset
    let eC : Fin Fset.card ≃ Fset := Fset.equivFin.symm
    have hmem (i : Fin Fset.card) : (eC i).1 ∈ 𝒞 ∧ (eC i).1 ⊆ Q :=
      hfin.mem_toFinset.1 (eC i).2
    choose d hd_le hM_nash φ hφ using fun i : Fin Fset.card ↦ hnash (eC i).1 (hmem i).1
    let M : Fin Fset.card → Set (Fin (m + 1) → ℝ) := fun i ↦ (eC i).1
    have hM_inj : Function.Injective M := fun i j h ↦ eC.injective (Subtype.ext h)
    have hQ_eq : Q = ⋃ i : Fin Fset.card, M i := by
      rw [← h𝒞.sUnion_sep_subset hadapt]
      ext x
      simp only [Set.mem_sUnion, Set.mem_iUnion]
      refine ⟨fun ⟨E, hEA, hxE⟩ ↦ ?_, fun ⟨i, hxi⟩ ↦ ⟨M i, hmem i, hxi⟩⟩
      exact ⟨eC.symm ⟨E, hfin.mem_toFinset.2 hEA⟩, by simpa [M] using hxE⟩
    have hdimQ_lt : semialgebraicDim Q < ((m + 1 : ℕ) : WithBot ℕ∞) :=
      semialgebraicDim_lt_of_hasFiniteToOneCoordProj (by omega) hQ hproj
    have hd_le_m : ∀ i : Fin Fset.card, d i ≤ m := by
      intro i
      have hle : semialgebraicDim (M i) ≤ semialgebraicDim Q :=
        TauCeti.semialgebraicDim_mono (hmem i).2
      have hlt : ((d i : ℕ) : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← (hM_nash i).semialgebraicDim_eq]
        exact hle.trans_lt hdimQ_lt
      have hlt_nat : d i < m + 1 := by exact_mod_cast hlt
      omega
    rw [hQ_eq]
    refine exists_hasCartesianGridBound_iUnion fun i ↦ ?_
    by_cases hdi_le : d i ≤ m - 1
    · exact exists_hasSemialgebraicGridBound_of_semialgebraicDim_le (by omega)
        (hM_nash i).isSemialgebraic
        (by rw [(hM_nash i).semialgebraicDim_eq]; exact_mod_cast (by omega : d i ≤ m + 1 - 2))
    · have hdi_eq : d i = m := by have := hd_le_m i; omega
      have hMi_sub_Q : M i ⊆ Q := (hmem i).2
      have hMi_proj : HasFiniteToOneCoordProj (m + 1) (M i) := hproj.mono hMi_sub_Q
      obtain ⟨hU_open, hM'ne, hU_iff⟩ :=
        exists_isolated_open_subset_of_cad_nash h𝒞 (fun j ↦ (hmem j).1) hM_inj hM_nash
          (hQ_eq ▸ hproj) hd_le_m i hdi_eq
      let U : Set (Fin (m + 1) → ℝ) := (closure (⋃ j ∈ Finset.univ.erase i, M j))ᶜ
      let M' : Set (Fin (m + 1) → ℝ) := M i ∩ U
      have hM'proj : HasFiniteToOneCoordProj (m + 1) M' := hMi_proj.mono Set.inter_subset_left
      let e_dim : Fin m ≃ Fin (d i) := finCongr hdi_eq.symm
      have hM_nash' : IsNashSubmanifold m (M i) :=
        (congrArg (fun k ↦ IsNashSubmanifold k (M i)) hdi_eq).mp (hM_nash i)
      have hφ' : IsNashDiffeomorphismOn m m (fun u ↦ φ i (u ∘ e_dim.symm))
          (openCube m) (M i) :=
        isNashDiffeomorphismOn_congr_dim hdi_eq (hφ i)
      obtain ⟨F, hF_irr, hFM, hF_deriv, p, hpM', hp_grad, W, hW, hWM'⟩ :=
        exists_irreducible_vanishing_of_isNashSubmanifold (s := m + 1) (by omega) hM_nash' hφ'
          Set.inter_subset_left ⟨U, hU_open, rfl⟩ hM'ne hM'proj
      by_cases hall : ∀ i₀ i₁ i₂ i₃ : Fin (m + 1),
          i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F
      · exfalso
        apply hrep
        rw [hQ_eq]
        obtain ⟨ε, hε_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open p hpM'.2
        let W' : Fin (m + 1) → Set ℝ := fun r ↦ W r ∩ Ioo (p r - ε) (p r + ε)
        have hW'_sub_U : Set.pi Set.univ W' ⊆ U := by
          intro x hx
          apply hball_U
          rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
          intro r
          have hr := (hx r (Set.mem_univ r)).2
          rw [Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hW'_sub_W : Set.pi Set.univ W' ⊆ Set.pi Set.univ W :=
          fun x hx r hr ↦ (hx r hr).1
        have hQW' : Set.pi Set.univ W' ∩ (⋃ j : Fin Fset.card, M j) =
            Set.pi Set.univ W' ∩ {x | MvPolynomial.eval x F = 0} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hxW', hxQ⟩
            have hxM' : x ∈ M' := (hU_iff x (hW'_sub_U hxW')).mp hxQ
            have hxWM' : x ∈ Set.pi Set.univ W ∩ M' := ⟨hW'_sub_W hxW', hxM'⟩
            rw [hWM'] at hxWM'
            exact ⟨hxW', hxWM'.2⟩
          · rintro ⟨hxW', hxF⟩
            have hxWM' : x ∈ Set.pi Set.univ W ∩ {x | MvPolynomial.eval x F = 0} :=
              ⟨hW'_sub_W hxW', hxF⟩
            rw [← hWM'] at hxWM'
            exact ⟨hxW', Set.mem_iUnion.mpr ⟨i, hxWM'.2.1⟩⟩
        exact hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE (by omega) hall (hFM p hpM'.1)
          hp_grad (fun r ↦ ⟨(hW r).1.inter isOpen_Ioo, (hW r).2, by linarith, by linarith⟩) hQW'
      · push Not at hall
        obtain ⟨i₀, i₁, i₂, i₃, h01, h02, h03, h12, h13, h23, hndvd⟩ := hall
        exact exists_hasSemialgebraicGridBound_of_not_dvd_additiveRatioPDE (by omega)
          (hM_nash i).isSemialgebraic hMi_proj h01 h02 h03 h12 h13 h23 hF_irr hFM hF_deriv hndvd

/-- **Smooth Elekes–Szabó dichotomy ($s \ge 4$).** For every semialgebraic subset
$Q \subseteq \mathbb{R}^s$ ($s \ge 4$) with finite-to-one $(s - 1)$-coordinate projections,
exclusively either there exists $c > 0$ with `HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c`, or
$Q$ admits a smooth $C^\infty$ (`ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) additive coordinate
representation (`HasSmoothAdditiveCoordRep s Q`). -/
theorem semialgebraic_elekes_szabo_smooth_dichotomy
    {s : ℕ} (hs : 4 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : IsSemialgebraic Q)
    (hproj : HasFiniteToOneCoordProj s Q) :
    Xor (∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c)
      (HasSmoothAdditiveCoordRep s Q) := by
  have hs2 : 2 ≤ s := by omega
  rcases semialgebraic_elekes_szabo_dichotomy hs hQ hproj with
    ⟨⟨c, hc, hgrid⟩, _⟩ | ⟨han, hngrid⟩
  · exact Or.inl ⟨⟨c, hc, hgrid⟩, fun hsmooth ↦
      not_and_hasCartesianGridBound_hasSmoothAdditiveCoordRep hs2
        (by linarith : (s : ℝ) - 4 / 3 < (s : ℝ) - 1) ⟨hgrid, hsmooth⟩⟩
  · exact Or.inr ⟨han.hasSmoothAdditiveCoordRep, hngrid⟩

/-- If $s \ge 4$ and $Q \subseteq \mathbb{R}^s$ is a semialgebraic set with finite-to-one
$(s - 1)$-coordinate projections admitting no smooth
$C^\infty$ (`ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) additive coordinate representation,
then there exists $c > 0$ such that `HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c`. -/
theorem exists_hasSemialgebraicGridBound_of_not_hasSmoothAdditiveCoordRep
    {s : ℕ} (hs : 4 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : IsSemialgebraic Q)
    (hproj : HasFiniteToOneCoordProj s Q)
    (hnot : ¬ HasSmoothAdditiveCoordRep s Q) :
    ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c := by
  rcases semialgebraic_elekes_szabo_smooth_dichotomy hs hQ hproj with ⟨hgrid, _⟩ | ⟨hsmooth, _⟩
  · exact hgrid
  · exact False.elim (hnot hsmooth)

/-- If $s \ge 4$ and $Q \subseteq \mathbb{R}^s$ is a semialgebraic set with finite-to-one
$(s - 1)$-coordinate projections admitting no local real-analytic additive coordinate
representation, then there exists $c > 0$ such that
`HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c`. -/
theorem exists_hasSemialgebraicGridBound_of_not_hasAnalyticAdditiveCoordRep
    {s : ℕ} (hs : 4 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : IsSemialgebraic Q)
    (hproj : HasFiniteToOneCoordProj s Q)
    (hnot : ¬ HasAnalyticAdditiveCoordRep s Q) :
    ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c := by
  rcases semialgebraic_elekes_szabo_dichotomy hs hQ hproj with ⟨hgrid, _⟩ | ⟨han, _⟩
  · exact hgrid
  · exact False.elim (hnot han)

section Witnesses

/-- Helper: irreducibility of a linear polynomial `X 0 + P` in `MvPolynomial (Fin 4) ℝ` where
`P` does not involve `X 0`. -/
private lemma irreducible_X_zero_add_of_pderiv_zero_eq_zero
    {P : MvPolynomial (Fin 4) ℝ} (hP : MvPolynomial.pderiv (0 : Fin 4) P = 0) :
    Irreducible (MvPolynomial.X 0 + P : MvPolynomial (Fin 4) ℝ) := by
  let e := MvPolynomial.finSuccEquiv ℝ 3
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  let b : MvPolynomial (Fin 3) ℝ := (e P).coeff 0
  have hP_deg0 : (e P).natDegree = 0 := by
    by_contra hne
    have hderiv_nz : (e P).derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hne
    have he0 : (e P).derivative = 0 := by
      have h1 : e (MvPolynomial.pderiv (0 : Fin 4) P) = (e P).derivative := by
        simpa [e, MvPolynomial.finSuccEquiv'_zero] using
          MvPolynomial.finSuccEquiv'_pderiv P (0 : Fin 4)
      rw [← h1, hP, map_zero]
    exact hderiv_nz he0
  have heP : e P = Polynomial.C b := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
  have heF : e (MvPolynomial.X 0 + P) = Polynomial.X + Polynomial.C b := by
    rw [map_add, MvPolynomial.finSuccEquiv_X_zero, heP]
  change Irreducible (e (MvPolynomial.X 0 + P))
  rw [heF]
  refine (Polynomial.Monic.irreducible_iff_natDegree (Polynomial.monic_X_add_C b)).mpr ⟨?_, ?_⟩
  · intro h1
    have hdeg := congrArg Polynomial.natDegree h1
    simp at hdeg
  · intro f g hf hg hfg
    have hsum : f.natDegree + g.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf.ne_zero hg.ne_zero, hfg, Polynomial.natDegree_X_add_C]
    omega

/-- **Non-vacuity witness for `raz_sharir_de_zeeuw_elekes_szabo_four` (standard Lean axioms).**
The bilinear polynomial $F = X_0 X_1 + X_2 X_3 - 1 \in \mathbb{R}[X_0, X_1, X_2, X_3]$ has
total degree at most $2$, is irreducible, has all four first partial derivatives nonzero, has
nonempty real zero locus (containing $(1, 1, 0, 0)$), and admits no local real-analytic additive
coordinate representation. -/
theorem bilinear_four_satisfies_raz_sharir_de_zeeuw_hyps :
    let F : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 - 1
    F.totalDegree ≤ 2 ∧
    Irreducible F ∧
    (∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0) ∧
    ¬ HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} ∧
    {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}.Nonempty := by
  let F : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 - 1
  have hdeg : F.totalDegree ≤ 2 := by
    have h01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have h23 : (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hadd : (MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h01 h23)
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hadd (by simp))
  have hirr : Irreducible F := by
    let e := MvPolynomial.finSuccEquiv ℝ 3
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    change Irreducible (e F)
    let a : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let b : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1 * MvPolynomial.X 2 - 1
    have heF : e F = Polynomial.C a * Polynomial.X + Polynomial.C b := by
      have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
      have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
      have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
      dsimp only [e, F, a, b]
      rw [h1, h2, h3]
      simp only [map_sub, map_add, map_mul, map_one, MvPolynomial.finSuccEquiv_X_zero,
        MvPolynomial.finSuccEquiv_X_succ]
      ring
    have ha_nz : a ≠ 0 := MvPolynomial.X_ne_zero 0
    have hdeg1 : (e F).natDegree = 1 := by
      rw [heF]
      have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ ha_nz
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_C, h1]
        exact Nat.zero_lt_one
    refine ⟨fun hu ↦ ?_, fun P Q hPQ ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      change (e F).natDegree = 0 at h0
      omega
    · have hP_nz : P ≠ 0 := fun h ↦ by
        have h0 := congrArg Polynomial.natDegree (by simpa [h] using hPQ : e F = 0)
        rw [hdeg1, Polynomial.natDegree_zero] at h0; omega
      have hQ_nz : Q ≠ 0 := fun h ↦ by
        have h0 := congrArg Polynomial.natDegree (by simpa [h] using hPQ : e F = 0)
        rw [hdeg1, Polynomial.natDegree_zero] at h0; omega
      have hsum : P.natDegree + Q.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul hP_nz hQ_nz, ← hPQ, hdeg1]
      have hC_unit : ∀ {R : Polynomial (MvPolynomial (Fin 3) ℝ)},
          R ≠ 0 → R.natDegree = 0 → R ∣ e F → IsUnit R := by
        intro R hR_nz hR_deg hR_dvd
        let c := R.coeff 0
        have hRc : R = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
        have hc_nz : c ≠ 0 := fun h0 ↦ hR_nz (by rw [hRc, h0, map_zero])
        rw [hRc, Polynomial.C_dvd_iff_dvd_coeff] at hR_dvd
        have hca : c ∣ a := by simpa [heF] using hR_dvd 1
        have hcb : c ∣ b := by simpa [heF] using hR_dvd 0
        obtain ⟨q, hq⟩ := hca
        have hq_nz : q ≠ 0 := fun h0 ↦ ha_nz (by simp [hq, h0])
        have htd : c.totalDegree + q.totalDegree = 1 := by
          rw [← MvPolynomial.totalDegree_mul_of_isDomain hc_nz hq_nz, ← hq,
            MvPolynomial.totalDegree_X]
        have hc_td0 : c.totalDegree = 0 := by
          by_contra h0
          have hq_td0 : q.totalDegree = 0 := by omega
          obtain ⟨u, hu⟩ := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq_nz).mpr hq_td0
          have ha_dvd_c : a ∣ c := ⟨(u⁻¹ : _), by
            have hacu : a = c * (u : MvPolynomial (Fin 3) ℝ) := by rw [hq, hu]
            calc c = c * ((u : MvPolynomial (Fin 3) ℝ) * (u⁻¹ : _)) := by simp
              _ = a * (u⁻¹ : _) := by rw [← mul_assoc, ← hacu]⟩
          obtain ⟨r, hr⟩ := ha_dvd_c.trans hcb
          have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → ℝ)) hr
          simp [a, b] at hev
        rw [hRc]
        exact Polynomial.isUnit_C.mpr
          ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hc_nz).mpr hc_td0)
      rcases (by omega : P.natDegree = 0 ∨ Q.natDegree = 0) with hP0 | hQ0
      · exact Or.inl (hC_unit hP_nz hP0 ⟨Q, hPQ⟩)
      · exact Or.inr (hC_unit hQ_nz hQ0 ⟨P, by rw [mul_comm, hPQ]⟩)
  have hderiv : ∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0 := by
    intro r hr
    have hev := congrArg (MvPolynomial.eval (1 : Fin 4 → ℝ)) hr
    fin_cases r <;> simp [F, MvPolynomial.pderiv_X] at hev
  have hne : {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}.Nonempty :=
    ⟨![1, 1, 0, 0], by simp [F]⟩
  exact ⟨hdeg, hirr, hderiv, not_hasAnalyticAdditiveCoordRep_bilinear_four, hne⟩

/-- **Concrete grid-bound corollary for the four-dimensional bilinear hypersurface.**
There exists $c > 0$ such that `{x : Fin 4 → ℝ | x 0 * x 1 + x 2 * x 3 - 1 = 0}` satisfies the
Cartesian grid bound $|P| \le c n^{8/3}$. -/
theorem exists_hasSemialgebraicGridBound_bilinear_four :
    ∃ c : ℝ, 0 < c ∧
      HasCartesianGridBound 4
        {x : Fin 4 → ℝ | MvPolynomial.eval x
          (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 - 1) = 0}
        ((4 : ℝ) - 4 / 3) c := by
  obtain ⟨hdeg, hirr, hderiv, hnot, -⟩ := bilinear_four_satisfies_raz_sharir_de_zeeuw_hyps
  obtain ⟨c, hc_pos, hbound⟩ := raz_sharir_de_zeeuw_elekes_szabo_four 2
  exact ⟨c, hc_pos, hbound _ hdeg hirr hderiv hnot⟩

/-- **Sharpness of `¬ HasAnalyticAdditiveCoordRep` at $s = 4$ (standard Lean axioms).**
The hyperplane polynomial $F = X_0 + X_1 + X_2 + X_3 \in \mathbb{R}[X_0, X_1, X_2, X_3]$ is
irreducible of degree $1$ with all first partial derivatives nonzero, satisfies
`HasAnalyticAdditiveCoordRep 4 {x | eval x F = 0}`, and fails the $O(n^{8/3})$ grid bound. -/
theorem sumZeroHyperplane_four_sharpness :
    let F : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3
    F.totalDegree ≤ 1 ∧
    Irreducible F ∧
    (∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0) ∧
    HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} ∧
    ¬ ∃ c : ℝ, 0 < c ∧
      HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
        ((4 : ℝ) - 4 / 3) c := by
  let F : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3
  have hset : {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} = sumZeroHyperplane 4 := by
    ext x
    simp [F, mem_sumZeroHyperplane_iff, Fin.sum_univ_four]
  have hdeg : F.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
  have hirr : Irreducible F := by
    have hF_eq : F = MvPolynomial.X 0 +
        (MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3) := by
      dsimp only [F]; ring
    rw [hF_eq]
    refine irreducible_X_zero_add_of_pderiv_zero_eq_zero ?_
    simp [MvPolynomial.pderiv_X]
  have hderiv : ∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0 := by
    intro r hr
    have hev := congrArg (MvPolynomial.eval (0 : Fin 4 → ℝ)) hr
    fin_cases r <;> simp [F, MvPolynomial.pderiv_X] at hev
  dsimp only
  dsimp only [F] at hset
  rw [hset]
  exact ⟨hdeg, hirr, hderiv, hasAnalyticAdditiveCoordRep_sumZeroHyperplane 4,
    fun ⟨c, _, hc⟩ ↦ not_exists_hasCartesianGridBound_sumZeroHyperplane (s := 4)
      (by decide) (by norm_num) ⟨c, hc⟩⟩

/-- **Sharpness of `∀ r, pderiv r F ≠ 0` at $s = 4$ (standard Lean axioms).**
The three-variable polynomial $F = X_0 + X_1 + X_2 \in \mathbb{R}[X_0, X_1, X_2, X_3]$ is
irreducible of degree $1$ with $\partial_3 F = 0$; its zero locus fails both
`HasAnalyticAdditiveCoordRep` and the $O(n^{8/3})$ grid bound, showing that non-degeneracy in
every coordinate cannot be omitted from `raz_sharir_de_zeeuw_elekes_szabo_four`. -/
theorem threeVarSum_four_sharpness :
    let F : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    F.totalDegree ≤ 1 ∧
    Irreducible F ∧
    MvPolynomial.pderiv (3 : Fin 4) F = 0 ∧
    ¬ HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} ∧
    ¬ ∃ c : ℝ, 0 < c ∧
      HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
        ((4 : ℝ) - 4 / 3) c := by
  classical
  let F : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have hdeg : F.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
  have hirr : Irreducible F := by
    have hF_eq : F = MvPolynomial.X 0 + (MvPolynomial.X 1 + MvPolynomial.X 2) := by
      dsimp only [F]; ring
    rw [hF_eq]
    refine irreducible_X_zero_add_of_pderiv_zero_eq_zero ?_
    simp [MvPolynomial.pderiv_X]
  have hp3 : MvPolynomial.pderiv (3 : Fin 4) F = 0 := by
    simp [F, MvPolynomial.pderiv_X]
  have hnot_rep : ¬ HasAnalyticAdditiveCoordRep 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} := by
    rintro ⟨U, V, hU, hV, h0V, π, ψ, -, -, hbij, hinv, hiff⟩
    let x₀ : Fin 4 → ℝ := fun i ↦ ψ i 0
    have hx₀_U : ∀ i : Fin 4, x₀ i ∈ U i := fun i ↦ by
      obtain ⟨u, hu, hπu⟩ := (hbij i).surjOn h0V
      have hψu : ψ i 0 = u := by rw [← hπu]; exact (hinv i).1 hu
      simpa [x₀, hψu] using hu
    have hπx₀ : ∀ i : Fin 4, π i (x₀ i) = 0 := fun i ↦ (hinv i).2 h0V
    have hx₀_mem : MvPolynomial.eval x₀ F = 0 :=
      (hiff x₀ hx₀_U).mp (by simp [hπx₀])
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hU 3) (x₀ 3) (hx₀_U 3)
    let t : ℝ := x₀ 3 + ε / 2
    have ht_U : t ∈ U 3 := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |t - x₀ 3| = ε / 2 := by
        rw [show t - x₀ 3 = ε / 2 by ring, abs_of_pos (half_pos hε_pos)]
      linarith)
    let x₁ : Fin 4 → ℝ := Function.update x₀ 3 t
    have hx₁_U : ∀ i : Fin 4, x₁ i ∈ U i := fun i ↦ by
      by_cases hi : i = 3
      · subst hi; simpa [x₁] using ht_U
      · simpa [x₁, hi] using hx₀_U i
    have hx₁_mem : MvPolynomial.eval x₁ F = 0 := by
      simpa [F, x₁] using hx₀_mem
    have hsum1 : ∑ i : Fin 4, π i (x₁ i) = 0 := (hiff x₁ hx₁_U).mpr hx₁_mem
    have hπt : π 3 t = 0 := by
      rw [Fin.sum_univ_four] at hsum1
      have h0 : x₁ 0 = x₀ 0 := by simp [x₁]
      have h1 : x₁ 1 = x₀ 1 := by simp [x₁]
      have h2 : x₁ 2 = x₀ 2 := by simp [x₁]
      have h3 : x₁ 3 = t := by simp [x₁]
      rw [h0, h1, h2, h3, hπx₀ 0, hπx₀ 1, hπx₀ 2] at hsum1
      linarith
    have ht_eq : t = x₀ 3 := (hbij 3).injOn ht_U (hx₀_U 3) (hπt.trans (hπx₀ 3).symm)
    dsimp only [t] at ht_eq
    linarith
  have hnot_grid :
      ¬ ∃ c : ℝ, 0 < c ∧
        HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
          ((4 : ℝ) - 4 / 3) c := by
    rintro ⟨c, hc_pos, hbound⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((4 * c) ^ (3 : ℕ) + 1)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hpos : (0 : ℝ) < (4 * c) ^ (3 : ℕ) + 1 := by positivity
      rw [hm0, Nat.cast_zero] at hm
      linarith
    let S₀ : Finset ℝ := (Finset.range m).image (Nat.cast : ℕ → ℝ)
    let S₂ : Finset ℝ := (Finset.range (2 * m)).image (fun k : ℕ ↦ -(k : ℝ))
    let S₃ : Finset ℝ := (Finset.range (2 * m)).image (Nat.cast : ℕ → ℝ)
    let S : Fin 4 → Finset ℝ := ![S₀, S₀, S₂, S₃]
    have hS_le : ∀ i : Fin 4, (S i).card ≤ 2 * m := by
      intro i
      fin_cases i
      · exact (Finset.card_image_le).trans (by simp; omega)
      · exact (Finset.card_image_le).trans (by simp; omega)
      · exact (Finset.card_image_le).trans (by simp)
      · exact (Finset.card_image_le).trans (by simp)
    let idxSet : Finset (ℕ × ℕ × ℕ) :=
      Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range (2 * m))
    let φ : (ℕ × ℕ × ℕ) → (Fin 4 → ℝ) :=
      fun p ↦ ![(p.1 : ℝ), (p.2.1 : ℝ), -((p.1 + p.2.1 : ℕ) : ℝ), (p.2.2 : ℝ)]
    have hφ_inj : Set.InjOn φ (idxSet : Set (ℕ × ℕ × ℕ)) := by
      intro p _ q _ hpq
      have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrFun hpq 0
      have h1 : (p.2.1 : ℝ) = (q.2.1 : ℝ) := congrFun hpq 1
      have h3 : (p.2.2 : ℝ) = (q.2.2 : ℝ) := congrFun hpq 3
      exact Prod.ext (Nat.cast_injective h0)
        (Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h3))
    let P : Finset (Fin 4 → ℝ) := idxSet.image φ
    have hP_grid : P ⊆ Fintype.piFinset S := by
      intro x hx
      obtain ⟨⟨a, b, d⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [idxSet, Finset.mem_product, Finset.mem_range] at hp
      rw [Fintype.mem_piFinset]
      intro i
      fin_cases i
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr hp.1, rfl⟩
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hp.2.1, rfl⟩
      · exact Finset.mem_image.mpr ⟨a + b, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hp.2.2, rfl⟩
    have hP_F : (↑P : Set (Fin 4 → ℝ)) ⊆ {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} := by
      intro x hx
      obtain ⟨⟨a, b, d⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      simp [F, φ]
    have hP_card : P.card = 2 * m ^ 3 := by
      rw [Finset.card_image_of_injOn hφ_inj]
      simp only [idxSet, Finset.card_product, Finset.card_range]
      ring
    have hle := hbound (2 * m) S P hS_le hP_grid hP_F
    rw [hP_card] at hle
    have hpos_2m : (0 : ℝ) < (2 * m : ℝ) := by positivity
    have hrpow_cube : (((2 * m : ℕ) : ℝ) ^ ((4 : ℝ) - 4 / 3)) ^ (3 : ℕ) =
        ((2 * m : ℝ) ^ (8 : ℕ)) := by
      rw [← Real.rpow_natCast (((2 * m : ℕ) : ℝ) ^ ((4 : ℝ) - 4 / 3)) 3,
        ← Real.rpow_mul (by positivity)]
      have hexp : ((4 : ℝ) - 4 / 3) * (3 : ℕ) = ((8 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      push_cast
      rfl
    have hle_cube : ((2 * m ^ 3 : ℕ) : ℝ) ^ (3 : ℕ) ≤
        (c * ((2 * m : ℕ) : ℝ) ^ ((4 : ℝ) - 4 / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle 3
    rw [mul_pow, hrpow_cube] at hle_cube
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hle_m : (m : ℝ) ≤ (4 * c) ^ (3 : ℕ) := by
      have h1 : (8 : ℝ) * (m : ℝ) ^ 9 ≤ (256 : ℝ) * c ^ 3 * (m : ℝ) ^ 8 := by
        push_cast at hle_cube
        linarith [show (2 * (m : ℝ) ^ 3) ^ 3 = 8 * (m : ℝ) ^ 9 by ring,
          show c ^ 3 * (2 * (m : ℝ)) ^ 8 = 256 * c ^ 3 * (m : ℝ) ^ 8 by ring]
      have h2 : (8 : ℝ) * (m : ℝ) ^ 8 * (m : ℝ) ≤ (8 : ℝ) * (m : ℝ) ^ 8 * (32 * c ^ 3) := by
        linarith [show (8 : ℝ) * (m : ℝ) ^ 8 * (m : ℝ) = 8 * (m : ℝ) ^ 9 by ring,
          show (8 : ℝ) * (m : ℝ) ^ 8 * (32 * c ^ 3) = 256 * c ^ 3 * (m : ℝ) ^ 8 by ring]
      have h3 : (m : ℝ) ≤ 32 * c ^ 3 :=
        le_of_mul_le_mul_left h2 (by positivity)
      have h4 : (4 * c) ^ (3 : ℕ) = 64 * c ^ 3 := by ring
      have hc3 : 0 ≤ c ^ 3 := by positivity
      linarith
    linarith
  exact ⟨hdeg, hirr, hp3, hnot_rep, hnot_grid⟩

end Witnesses

end PaperLib.RealAlgebraic
