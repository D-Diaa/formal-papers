module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CastelnuovoNumber
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla

/-!
# Curve Moduli Cone Algebra, Severi Varieties, and Hurwitz Monodromy Foundations

Under standard Lean axioms, algebraic and combinatorial foundations for curve moduli divisor cones,
Severi varieties of nodal plane curves, and Hurwitz transposition monodromy:

1. **Elliptic-tail intersection functional**: Cornalba--Harris test-curve functional
   `ellipticTailDeg` on `CurveModuliPicQ g` ($g \ge 2$), vanishing on Teixidor's theta-null class
   and Harris--Mumford's odd-genus Brill--Noether class.
2. **Severi nodal plane curve foundations**: homogeneous ternary monomials and forms
   (`ternaryMonomial`, `ternaryForm`), projective singular locus (`projectiveSingularLocus`),
   nodal plane curve forms (`IsNodalPlaneCurveForm`), Severi locus (`severiFormSet`), and
   Severi vanishing ideal (`severiIdeal`).
3. **Hurwitz monodromy foundations**: transitive transposition tuples (`IsHurwitzMonodromy`),
   elementary braid moves (`hurwitzMove`), and braid equivalence (`HurwitzEquiv`).
4. **Cornalba--Harris cone consequences and Khosla--Farkas slope theorems**: parameterized cone
   consequences on `CurveModuliPicQ g` and Castelnuovo-scaled Khosla--Farkas slope elimination.

## Main definitions

* `PaperLib.AlgebraicGeometry.Moduli.ellipticTailDeg`: Cornalba--Harris elliptic-tail test-curve
  intersection functional on `CurveModuliPicQ g` ($g \ge 2$).
* `PaperLib.AlgebraicGeometry.Moduli.ternaryMonomial`,
  `PaperLib.AlgebraicGeometry.Moduli.ternaryForm`,
  `PaperLib.AlgebraicGeometry.Moduli.projectiveSingularLocus`,
  `PaperLib.AlgebraicGeometry.Moduli.IsNodalPlaneCurveForm`,
  `PaperLib.AlgebraicGeometry.Moduli.severiFormSet`,
  `PaperLib.AlgebraicGeometry.Moduli.severiIdeal`: homogeneous ternary forms, projective singular
  loci, nodal plane curve predicates, and Severi loci and vanishing ideals.
* `PaperLib.AlgebraicGeometry.Moduli.IsHurwitzMonodromy`,
  `PaperLib.AlgebraicGeometry.Moduli.hurwitzMove`,
  `PaperLib.AlgebraicGeometry.Moduli.HurwitzEquiv`: transitive transposition tuples, elementary
  Hurwitz braid moves, and braid equivalence.

## Main results

* `PaperLib.AlgebraicGeometry.Moduli.ellipticTailDeg_smul_hodgeClass_sub_totalBoundaryClass`,
  `PaperLib.AlgebraicGeometry.Moduli.ellipticTailDeg_teixidorThetaNullClass`,
  `PaperLib.AlgebraicGeometry.Moduli.ellipticTailDeg_harrisMumfordBrillNoetherClass`: elliptic-tail
  intersection formulas and vanishing on classical tautological divisors.
* `PaperLib.AlgebraicGeometry.Moduli.isHomogeneous_ternaryMonomial`,
  `PaperLib.AlgebraicGeometry.Moduli.isHomogeneous_ternaryForm`,
  `PaperLib.AlgebraicGeometry.Moduli.exists_and_exists_not_isNodalPlaneCurveForm_rat`: homogeneity
  and non-tautology witnesses for nodal plane curve forms.
* `PaperLib.AlgebraicGeometry.Moduli.hurwitzEquiv_of_move`,
  `PaperLib.AlgebraicGeometry.Moduli.hurwitzEquiv_refl`,
  `PaperLib.AlgebraicGeometry.Moduli.hurwitzEquiv_symm`,
  `PaperLib.AlgebraicGeometry.Moduli.hurwitzEquiv_trans`: equivalence laws for Hurwitz braid
  equivalence.
* `PaperLib.AlgebraicGeometry.Moduli.cornalbaHarris_kappaOne_ample_and_hodge_mem`,
  `PaperLib.AlgebraicGeometry.Moduli.seven_lambda_sub_deltaZero_isBigOn_of_cornalbaHarris`,
  `PaperLib.AlgebraicGeometry.Moduli.teixidorThetaNullClass_not_mem_amp_and_slope`,
  `PaperLib.AlgebraicGeometry.Moduli.harrisMumfordBrillNoetherClass_not_mem_amp_and_slope`,
  `PaperLib.AlgebraicGeometry.Moduli.exists_explicit_pointed_cornalbaHarris_cones`: Cornalba--Harris
  cone consequences, non-ampleness obstructions, and explicit pointed cone witnesses.
* `PaperLib.AlgebraicGeometry.Moduli.khoslaFarkas_weighted_slope_independent_of_coverDeg`,
  `PaperLib.AlgebraicGeometry.Moduli.khoslaFarkas_equalRank_farkasPopa_genusTen`,
  `PaperLib.AlgebraicGeometry.Moduli.khoslaNormalizedPush_degenerate_low_genus`:
  Castelnuovo-scaled Khosla--Farkas slope elimination and genus-$10$ Farkas--Popa witness.

## References

* M. Cornalba and J. Harris, *Divisor classes associated to families of stable varieties, with
  applications to the moduli space of curves*, Ann. Sci. École Norm. Sup. (4) **21** (1988), no. 3,
  455--475, DOI `10.24033/asens.1564`.
* J. Harris and D. Mumford, *On the Kodaira dimension of the moduli space of curves*, Invent.
  Math. **67** (1982), no. 1, 23--86, DOI `10.1007/bf01393371`.
* M. Teixidor i Bigas, *The divisor of curves with a vanishing theta-null*, Compositio Math.
  **66** (1988), no. 1, 15--22.
* J. Harris and I. Morrison, *Moduli of Curves*, Graduate Texts in Mathematics **187**, Springer,
  1998, DOI `10.1007/b98867`.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves*,
  Vol. I, Grundlehren der mathematischen Wissenschaften **267**, Springer, 1985,
  DOI `10.1007/978-1-4757-5323-3`.
* E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves*, Vol. II,
  Grundlehren der mathematischen Wissenschaften **268**, Springer, 2011,
  DOI `10.1007/978-3-540-69392-5`.
* J. Harris, *On the Severi problem*, Invent. Math. **84** (1986), no. 3, 445--461,
  DOI `10.1007/bf01388741`.
* W. Fulton, *Hurwitz schemes and irreducibility of moduli of algebraic curves*, Ann. of Math. (2)
  **90** (1969), no. 3, 542--575, DOI `10.2307/1970748`.
* D. Khosla, *Moduli spaces of curves with linear series and the slope conjecture*,
  arXiv:math/0608024 (2006), DOI `10.48550/arxiv.math/0608024`; published in Forum Math. **19**
  (2007), no. 4, 633--668, DOI `10.1515/FORUM.2007.026`.
* G. Farkas and M. Popa, *Effective divisors on $\overline{\mathcal{M}}_g$, curves on $K3$
  surfaces, and the slope conjecture*, J. Algebraic Geom. **14** (2005), no. 2, 241--267,
  DOI `10.1090/s1056-3911-04-00392-3`.
* G. Farkas, *Syzygies of curves and the effective cone of $\overline{\mathcal{M}}_g$*, Duke Math.
  J. **135** (2006), no. 1, 53--98, DOI `10.1215/s0012-7094-06-13512-3`.
* G. Farkas, *Koszul divisors on moduli spaces of curves*, Amer. J. Math. **131** (2009), no. 3,
  819--867, DOI `10.1353/ajm.0.0053`.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.Moduli

open _root_.AlgebraicGeometry

/-! ### 1. Geometric foundations -/

section EllipticTailFunctional

/-- The Cornalba--Harris **elliptic-tail test-curve intersection functional** on
$\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$ ($g \ge 2$), pairing
$a\lambda - \sum_i b_i \delta_i$ with the elliptic-tail pencil $C_1$ to yield
$a - 12 b_0 + b_1$. -/
@[expose] def ellipticTailDeg {g : ℕ} (hg : 2 ≤ g) : CurveModuliPicQ g →ₗ[ℚ] ℚ where
  toFun D := D.lambdaCoeff - 12 * D.boundaryNegCoeff 0 + D.boundaryNegCoeff ⟨1, by omega⟩
  map_add' D₁ D₂ := by simp; ring
  map_smul' c D := by simp; ring

/-- Definitional unfolding of `ellipticTailDeg` on `CurveModuliPicQ g` ($g \ge 2$). -/
lemma ellipticTailDeg_def {g : ℕ} (hg : 2 ≤ g) (D : CurveModuliPicQ g) :
    ellipticTailDeg hg D =
      D.lambdaCoeff - 12 * D.boundaryNegCoeff 0 + D.boundaryNegCoeff ⟨1, by omega⟩ := rfl

/-- Evaluation of `ellipticTailDeg` on a divisor class `D : CurveModuliPicQ g` ($g \ge 2$). -/
@[grind =] lemma ellipticTailDeg_apply {g : ℕ} (hg : 2 ≤ g) (D : CurveModuliPicQ g) :
    ellipticTailDeg hg D =
      D.lambdaCoeff - 12 * D.boundaryNegCoeff 0 + D.boundaryNegCoeff ⟨1, by omega⟩ := rfl

/-- The elliptic-tail intersection of the Hodge class $\lambda$ is $1$ ($g \ge 2$). -/
@[grind =] lemma ellipticTailDeg_hodgeClass {g : ℕ} (hg : 2 ≤ g) :
    ellipticTailDeg hg (hodgeClass g) = 1 := by simp [ellipticTailDeg_apply]

/-- The elliptic-tail intersection of the total boundary class $\delta$ is $11$ ($g \ge 2$). -/
@[grind =] lemma ellipticTailDeg_totalBoundaryClass {g : ℕ} (hg : 2 ≤ g) :
    ellipticTailDeg hg (totalBoundaryClass g) = 11 := by
  simp [ellipticTailDeg_apply]; norm_num

/-- The elliptic-tail intersection of $a\lambda - \delta$ is $a - 11$ ($g \ge 2$). -/
@[grind =] lemma ellipticTailDeg_smul_hodgeClass_sub_totalBoundaryClass {g : ℕ}
    (hg : 2 ≤ g) (a : ℚ) :
    ellipticTailDeg hg (a • hodgeClass g - totalBoundaryClass g) = a - 11 := by
  rw [map_sub, map_smul, ellipticTailDeg_hodgeClass, ellipticTailDeg_totalBoundaryClass]; simp

/-- The elliptic-tail intersection of Mumford's class $\kappa_1 = 12\lambda - \delta$ is $1$
($g \ge 2$). -/
@[grind =] lemma ellipticTailDeg_mumfordKappaOne {g : ℕ} (hg : 2 ≤ g) :
    ellipticTailDeg hg (mumfordKappaOne g) = 1 := by
  rw [mumfordKappaOne_def, ellipticTailDeg_smul_hodgeClass_sub_totalBoundaryClass]; norm_num

/-- Teixidor's theta-null class has zero intersection with the elliptic-tail pencil ($g \ge 3$). -/
theorem ellipticTailDeg_teixidorThetaNullClass {g : ℕ} (hg : 3 ≤ g) :
    ellipticTailDeg (by omega : 2 ≤ g) (teixidorThetaNullClass g) = 0 := by
  have hne : (⟨1, by omega⟩ : Fin (g / 2 + 1)) ≠ 0 := by simp [Fin.ext_iff]
  rw [ellipticTailDeg_apply, teixidorThetaNullClass_lambdaCoeff,
    teixidorThetaNullClass_boundaryNegCoeff_zero,
    teixidorThetaNullClass_boundaryNegCoeff_of_ne_zero g hne]
  have hpow : (2 : ℚ) ^ g = 8 * (2 : ℚ) ^ (g - 3) :=
    calc (2 : ℚ) ^ g = (2 : ℚ) ^ ((g - 3) + 3) := by congr 1; omega
      _ = 8 * (2 : ℚ) ^ (g - 3) := by rw [pow_add]; ring
  have hpow1 : (2 : ℚ) ^ (g - 1) = 4 * (2 : ℚ) ^ (g - 3) :=
    calc (2 : ℚ) ^ (g - 1) = (2 : ℚ) ^ ((g - 3) + 2) := by congr 1; omega
      _ = 4 * (2 : ℚ) ^ (g - 3) := by rw [pow_add]; ring
  simp only [pow_one]
  rw [hpow, hpow1]; ring

/-- Harris--Mumford's odd-genus Brill--Noether class has zero elliptic-tail intersection
($m \ge 3$). -/
theorem ellipticTailDeg_harrisMumfordBrillNoetherClass {m : ℕ} (hm : 3 ≤ m) :
    ellipticTailDeg (by omega : 2 ≤ 2 * m - 1) (harrisMumfordBrillNoetherClass m) = 0 := by
  have hne : (⟨1, by omega⟩ : Fin ((2 * m - 1) / 2 + 1)) ≠ 0 := by simp [Fin.ext_iff]
  rw [ellipticTailDeg_apply, harrisMumfordBrillNoetherClass_lambdaCoeff,
    harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero,
    harrisMumfordBrillNoetherClass_boundaryNegCoeff_of_ne_zero m hne]
  simp only [Nat.cast_one]; ring

end EllipticTailFunctional

section SeveriFoundations

/-- The degree-`d` ternary monomial in `k[X₀, X₁, X₂]` indexed by `m : Sym (Fin 3) d`. -/
@[expose] noncomputable def ternaryMonomial (k : Type u) [CommRing k] {d : ℕ}
    (m : Sym (Fin 3) d) : MvPolynomial (Fin 3) k :=
  ((m : Multiset (Fin 3)).map MvPolynomial.X).prod

/-- Definitional unfolding of `ternaryMonomial` as a multiset product of `MvPolynomial.X`. -/
lemma ternaryMonomial_def (k : Type u) [CommRing k] {d : ℕ} (m : Sym (Fin 3) d) :
    ternaryMonomial k m = ((m : Multiset (Fin 3)).map MvPolynomial.X).prod := rfl

/-- Every `ternaryMonomial k m` ($m \in \mathrm{Sym}^d(\mathrm{Fin}\, 3)$) is homogeneous of
degree `d`. -/
theorem isHomogeneous_ternaryMonomial (k : Type u) [CommRing k] {d : ℕ} (m : Sym (Fin 3) d) :
    (ternaryMonomial k m).IsHomogeneous d := by
  rw [ternaryMonomial_def]
  rcases m with ⟨s, hs⟩
  have hprod : ∀ (t : Multiset (Fin 3)),
      (t.map (MvPolynomial.X (R := k))).prod.IsHomogeneous (Multiset.card t) := fun t ↦ by
    refine Multiset.induction_on t (by simpa using MvPolynomial.isHomogeneous_one (Fin 3) k)
      fun a t ih ↦ ?_
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (MvPolynomial.isHomogeneous_X k a).mul ih
  simpa [hs] using hprod s

/-- The homogeneous degree-`d` ternary form $\sum_m c_m X^m \in k[X_0, X_1, X_2]$. -/
@[expose] noncomputable def ternaryForm {k : Type u} [CommRing k] (d : ℕ)
    (c : Sym (Fin 3) d → k) : MvPolynomial (Fin 3) k :=
  ∑ m : Sym (Fin 3) d, MvPolynomial.C (c m) * ternaryMonomial k m

/-- Definitional unfolding of `ternaryForm` as a linear combination of degree-`d` monomials. -/
lemma ternaryForm_def {k : Type u} [CommRing k] (d : ℕ) (c : Sym (Fin 3) d → k) :
    ternaryForm d c = ∑ m : Sym (Fin 3) d, MvPolynomial.C (c m) * ternaryMonomial k m := rfl

/-- Every `ternaryForm d c` is homogeneous of degree `d`. -/
theorem isHomogeneous_ternaryForm {k : Type u} [CommRing k] (d : ℕ) (c : Sym (Fin 3) d → k) :
    (ternaryForm d c).IsHomogeneous d := by
  rw [ternaryForm_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (c m)).mul (isHomogeneous_ternaryMonomial k m)

/-- The **projective singular locus** of $F \in k[X_0, X_1, X_2]$ in
$\mathbb{P}^2_k = \mathrm{Projectivization}\ k\ (\mathrm{Fin}\, 3 \to k)$. -/
@[expose] def projectiveSingularLocus {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) :
    Set (Projectivization k (Fin 3 → k)) :=
  { q | ∀ (p : Fin 3 → k) (hp : p ≠ 0), Projectivization.mk k p hp = q →
      MvPolynomial.aeval p F = 0 ∧
        ∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j F) = 0 }

/-- Definitional unfolding of `projectiveSingularLocus` in $\mathbb{P}^2_k$. -/
lemma projectiveSingularLocus_def {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) :
    projectiveSingularLocus F =
      { q | ∀ (p : Fin 3 → k) (hp : p ≠ 0), Projectivization.mk k p hp = q →
        MvPolynomial.aeval p F = 0 ∧
          ∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j F) = 0 } := rfl

/-- Membership characterization for `projectiveSingularLocus F`: every nonzero representative `p`
of `q` vanishes on `F` and on all first partial derivatives `∂ⱼ F`. -/
@[grind =] lemma mem_projectiveSingularLocus_iff {k : Type u} [Field k]
    {F : MvPolynomial (Fin 3) k} {q : Projectivization k (Fin 3 → k)} :
    q ∈ projectiveSingularLocus F ↔
      ∀ (p : Fin 3 → k) (hp : p ≠ 0), Projectivization.mk k p hp = q →
        MvPolynomial.aeval p F = 0 ∧
          ∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j F) = 0 := Iff.rfl

/-- An **irreducible nodal plane curve form** of degree `d`: homogeneous of degree `d`,
irreducible, and every singular point `p ∈ k³ \ {0}` has nondegenerate Hessian (some nonzero
`2 × 2` minor of `(∂ᵢ ∂ⱼ F)(p)`). -/
@[expose] def IsNodalPlaneCurveForm {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (d : ℕ) : Prop :=
  F.IsHomogeneous d ∧ Irreducible F ∧
    ∀ p : Fin 3 → k, p ≠ 0 → MvPolynomial.aeval p F = 0 →
      (∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j F) = 0) →
      ∃ a b c e : Fin 3,
        MvPolynomial.aeval p (MvPolynomial.pderiv a (MvPolynomial.pderiv c F)) *
            MvPolynomial.aeval p (MvPolynomial.pderiv b (MvPolynomial.pderiv e F)) -
          MvPolynomial.aeval p (MvPolynomial.pderiv a (MvPolynomial.pderiv e F)) *
            MvPolynomial.aeval p (MvPolynomial.pderiv b (MvPolynomial.pderiv c F)) ≠ 0

/-- Definitional unfolding of `IsNodalPlaneCurveForm`. -/
lemma isNodalPlaneCurveForm_def {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) (d : ℕ) :
    IsNodalPlaneCurveForm F d =
      (F.IsHomogeneous d ∧ Irreducible F ∧
        ∀ p : Fin 3 → k, p ≠ 0 → MvPolynomial.aeval p F = 0 →
          (∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j F) = 0) →
          ∃ a b c e : Fin 3,
            MvPolynomial.aeval p (MvPolynomial.pderiv a (MvPolynomial.pderiv c F)) *
                MvPolynomial.aeval p (MvPolynomial.pderiv b (MvPolynomial.pderiv e F)) -
              MvPolynomial.aeval p (MvPolynomial.pderiv a (MvPolynomial.pderiv e F)) *
                MvPolynomial.aeval p (MvPolynomial.pderiv b (MvPolynomial.pderiv c F)) ≠ 0) := rfl

/-- Characterization of `IsNodalPlaneCurveForm F d` via homogeneity, irreducibility, and
nondegeneracy of the Hessian at every singular point in $k^3 \setminus \{0\}$. -/
@[grind =] lemma isNodalPlaneCurveForm_iff {k : Type u} [Field k]
    {F : MvPolynomial (Fin 3) k} {d : ℕ} :
    IsNodalPlaneCurveForm F d ↔
      F.IsHomogeneous d ∧ Irreducible F ∧
        ∀ p : Fin 3 → k, p ≠ 0 → MvPolynomial.aeval p F = 0 →
          (∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j F) = 0) →
          ∃ a b c e : Fin 3,
            MvPolynomial.aeval p (MvPolynomial.pderiv a (MvPolynomial.pderiv c F)) *
                MvPolynomial.aeval p (MvPolynomial.pderiv b (MvPolynomial.pderiv e F)) -
              MvPolynomial.aeval p (MvPolynomial.pderiv a (MvPolynomial.pderiv e F)) *
                MvPolynomial.aeval p (MvPolynomial.pderiv b (MvPolynomial.pderiv c F)) ≠ 0 :=
  Iff.rfl

/-- **Witness (`IsNodalPlaneCurveForm` non-tautology over `ℚ`, under standard Lean axioms)**:
`MvPolynomial.X 0` is an irreducible nodal plane curve form of degree `1`, whereas `0` is not. -/
theorem exists_and_exists_not_isNodalPlaneCurveForm_rat :
    (∃ F : MvPolynomial (Fin 3) ℚ, IsNodalPlaneCurveForm F 1) ∧
      (∃ F : MvPolynomial (Fin 3) ℚ, ¬ IsNodalPlaneCurveForm F 1) := by
  refine ⟨⟨MvPolynomial.X 0, ?_⟩, ⟨0, fun h ↦ h.2.1.ne_zero rfl⟩⟩
  refine ⟨MvPolynomial.isHomogeneous_X ℚ 0, MvPolynomial.prime_X.irreducible,
    fun p _ _ hgrad ↦ ?_⟩
  have h0 := hgrad 0
  simp [MvPolynomial.pderiv_X] at h0

/-- The **Severi locus** $V_{d, g} \subset k^{\binom{d+2}{2}}$ of irreducible nodal plane curves
of degree `d` and geometric genus `g` (finite singular locus with `g + δ = (d - 1).choose 2`). -/
@[expose] def severiFormSet (k : Type u) [Field k] (d g : ℕ) : Set (Sym (Fin 3) d → k) :=
  { c | IsNodalPlaneCurveForm (ternaryForm d c) d ∧
        (projectiveSingularLocus (ternaryForm d c)).Finite ∧
        g + Nat.card (projectiveSingularLocus (ternaryForm d c)) = (d - 1).choose 2 }

/-- Definitional unfolding of the Severi locus `severiFormSet`. -/
lemma severiFormSet_def (k : Type u) [Field k] (d g : ℕ) :
    severiFormSet k d g =
      { c | IsNodalPlaneCurveForm (ternaryForm d c) d ∧
            (projectiveSingularLocus (ternaryForm d c)).Finite ∧
            g + Nat.card (projectiveSingularLocus (ternaryForm d c)) = (d - 1).choose 2 } := rfl

/-- Membership characterization for `severiFormSet k d g`. -/
@[grind =] lemma mem_severiFormSet_iff {k : Type u} [Field k] {d g : ℕ}
    {c : Sym (Fin 3) d → k} :
    c ∈ severiFormSet k d g ↔
      IsNodalPlaneCurveForm (ternaryForm d c) d ∧
        (projectiveSingularLocus (ternaryForm d c)).Finite ∧
        g + Nat.card (projectiveSingularLocus (ternaryForm d c)) = (d - 1).choose 2 := Iff.rfl

/-- The **Severi vanishing ideal** $I(\overline{V}_{d, g}) \subseteq
k[\mathrm{Sym}^d(\mathrm{Fin}\, 3)]$ of the Zariski closure of the Severi affine cone. -/
@[expose] noncomputable def severiIdeal (k : Type u) [Field k] (d g : ℕ) :
    Ideal (MvPolynomial (Sym (Fin 3) d) k) :=
  ⨅ c ∈ severiFormSet k d g, RingHom.ker (MvPolynomial.eval c)

/-- Definitional unfolding of the Severi vanishing ideal `severiIdeal`. -/
lemma severiIdeal_def (k : Type u) [Field k] (d g : ℕ) :
    severiIdeal k d g = ⨅ c ∈ severiFormSet k d g, RingHom.ker (MvPolynomial.eval c) := rfl

/-- Membership characterization for `severiIdeal k d g`: a polynomial lies in the Severi ideal
iff it vanishes at every coefficient vector in `severiFormSet k d g`. -/
@[grind =] lemma mem_severiIdeal_iff {k : Type u} [Field k] {d g : ℕ}
    {P : MvPolynomial (Sym (Fin 3) d) k} :
    P ∈ severiIdeal k d g ↔ ∀ c ∈ severiFormSet k d g, MvPolynomial.eval c P = 0 := by
  simp [severiIdeal_def]

end SeveriFoundations

section HurwitzMonodromyFoundations

/-- A length-`b` family `τ : Fin b → Equiv.Perm (Fin n)` is a **Hurwitz monodromy** if each `τ i`
is a swap, `(List.ofFn τ).prod = 1`, and `Subgroup.closure (Set.range τ)` acts transitively on
`Fin n`. -/
@[expose] def IsHurwitzMonodromy (n b : ℕ) (τ : Fin b → Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin b, (τ i).IsSwap) ∧ (List.ofFn τ).prod = 1 ∧
    MulAction.IsPretransitive (Subgroup.closure (Set.range τ)) (Fin n)

/-- Definitional unfolding of `IsHurwitzMonodromy`. -/
lemma isHurwitzMonodromy_def (n b : ℕ) (τ : Fin b → Equiv.Perm (Fin n)) :
    IsHurwitzMonodromy n b τ =
      ((∀ i : Fin b, (τ i).IsSwap) ∧ (List.ofFn τ).prod = 1 ∧
        MulAction.IsPretransitive (Subgroup.closure (Set.range τ)) (Fin n)) := rfl

/-- Characterization of `IsHurwitzMonodromy n b τ` via swaps, trivial ordered product, and
transitivity on `Fin n`. -/
@[grind =] lemma isHurwitzMonodromy_iff {n b : ℕ} {τ : Fin b → Equiv.Perm (Fin n)} :
    IsHurwitzMonodromy n b τ ↔
      (∀ i : Fin b, (τ i).IsSwap) ∧ (List.ofFn τ).prod = 1 ∧
        MulAction.IsPretransitive (Subgroup.closure (Set.range τ)) (Fin n) := Iff.rfl

/-- Elementary **Hurwitz braid move** $\sigma_i$ ($0 \le i < b - 1$) replacing
`(τ_i, τ_{i+1})` by `(τ_{i+1}, τ_{i+1}⁻¹ τ_i τ_{i+1})`. -/
@[expose] def hurwitzMove {n b : ℕ} (i : Fin (b - 1)) (τ : Fin b → Equiv.Perm (Fin n)) :
    Fin b → Equiv.Perm (Fin n) :=
  fun j ↦
    if j.val = i.val then τ ⟨i.val + 1, by omega⟩
    else if j.val = i.val + 1 then
      (τ ⟨i.val + 1, by omega⟩)⁻¹ * τ ⟨i.val, by omega⟩ * τ ⟨i.val + 1, by omega⟩
    else τ j

/-- Definitional unfolding of `hurwitzMove` at index `j : Fin b`. -/
lemma hurwitzMove_def {n b : ℕ} (i : Fin (b - 1)) (τ : Fin b → Equiv.Perm (Fin n)) (j : Fin b) :
    hurwitzMove i τ j =
      if j.val = i.val then τ ⟨i.val + 1, by omega⟩
      else if j.val = i.val + 1 then
        (τ ⟨i.val + 1, by omega⟩)⁻¹ * τ ⟨i.val, by omega⟩ * τ ⟨i.val + 1, by omega⟩
      else τ j := rfl

/-- **Hurwitz braid equivalence** generated by elementary Hurwitz braid moves `hurwitzMove`. -/
@[expose] def HurwitzEquiv (n b : ℕ) :
    (Fin b → Equiv.Perm (Fin n)) → (Fin b → Equiv.Perm (Fin n)) → Prop :=
  Relation.EqvGen fun τ₁ τ₂ ↦ ∃ i : Fin (b - 1), hurwitzMove i τ₁ = τ₂

/-- Definitional unfolding of `HurwitzEquiv` as the equivalence relation generated by
`hurwitzMove`. -/
lemma hurwitzEquiv_def (n b : ℕ) :
    HurwitzEquiv n b =
      Relation.EqvGen (fun τ₁ τ₂ ↦ ∃ i : Fin (b - 1), hurwitzMove i τ₁ = τ₂) := rfl

/-- Applying an elementary Hurwitz braid move `hurwitzMove i` yields a `HurwitzEquiv` tuple. -/
theorem hurwitzEquiv_of_move {n b : ℕ} (i : Fin (b - 1)) (τ : Fin b → Equiv.Perm (Fin n)) :
    HurwitzEquiv n b τ (hurwitzMove i τ) :=
  Relation.EqvGen.rel _ _ ⟨i, rfl⟩

/-- Reflexivity of `HurwitzEquiv`. -/
theorem hurwitzEquiv_refl {n b : ℕ} (τ : Fin b → Equiv.Perm (Fin n)) :
    HurwitzEquiv n b τ τ := Relation.EqvGen.refl τ

/-- Symmetry of `HurwitzEquiv`. -/
theorem hurwitzEquiv_symm {n b : ℕ} {τ₁ τ₂ : Fin b → Equiv.Perm (Fin n)}
    (h : HurwitzEquiv n b τ₁ τ₂) : HurwitzEquiv n b τ₂ τ₁ := Relation.EqvGen.symm _ _ h

/-- Transitivity of `HurwitzEquiv`. -/
theorem hurwitzEquiv_trans {n b : ℕ} {τ₁ τ₂ τ₃ : Fin b → Equiv.Perm (Fin n)}
    (h₁ : HurwitzEquiv n b τ₁ τ₂) (h₂ : HurwitzEquiv n b τ₂ τ₃) :
    HurwitzEquiv n b τ₁ τ₃ := Relation.EqvGen.trans _ _ _ h₁ h₂

end HurwitzMonodromyFoundations

/-! ### 2. Cornalba--Harris cone consequences and Khosla--Farkas slope theorems -/

section CornalbaHarrisConeConsequences

/-- **Cornalba--Harris ampleness of $\kappa_1$ and effectivity of $\lambda$**: for any rational
cones `amp ≤ eff` on `CurveModuliPicQ g` satisfying the Cornalba--Harris threshold
`a • λ - δ ∈ amp ↔ 11 < a`, with `0 ∈ eff` and every boundary class `δᵢ ∈ eff`, Mumford's class
`κ₁ = 12λ - δ` is ample and big, and the Hodge class `λ` lies in `eff`. -/
theorem cornalbaHarris_kappaOne_ample_and_hodge_mem {g : ℕ}
    {amp eff : ConvexCone ℚ (CurveModuliPicQ g)}
    (hCH : ∀ a : ℚ, a • hodgeClass g - totalBoundaryClass g ∈ amp ↔ 11 < a)
    (hle : amp ≤ eff) (h0 : (0 : CurveModuliPicQ g) ∈ eff)
    (hδ : ∀ i : Fin (g / 2 + 1), boundaryClass g i ∈ eff) :
    mumfordKappaOne g ∈ amp ∧ hodgeClass g ∈ eff ∧
      amp.IsBigOn eff (mumfordKappaOne g) := by
  have hκ : mumfordKappaOne g ∈ amp := by
    rw [mumfordKappaOne_def]; exact (hCH 12).mpr (by norm_num)
  have hδtot : totalBoundaryClass g ∈ eff := by
    rw [totalBoundaryClass_def]
    simpa only [one_smul] using
      ConvexCone.sum_nonneg_smul_mem h0 Finset.univ (fun _ _ ↦ zero_le_one) (fun i _ ↦ hδ i)
  have h12lam : (12 : ℚ) • hodgeClass g ∈ eff := by
    have hEq : mumfordKappaOne g + totalBoundaryClass g = (12 : ℚ) • hodgeClass g := by
      rw [mumfordKappaOne_def, sub_add_cancel]
    rw [← hEq]; exact eff.add_mem (hle hκ) hδtot
  have hlam : hodgeClass g ∈ eff := by
    simpa [smul_smul] using eff.smul_mem (by norm_num : (0 : ℚ) < 1 / 12) h12lam
  exact ⟨hκ, hlam, ConvexCone.IsBigOn.of_mem_amp h0 hκ⟩

/-- **$\mathbb{Q}$-bigness of $7\lambda - \delta_0$ under the Cornalba--Harris criterion**:
whenever `amp` satisfies `a • λ - δ ∈ amp ↔ 11 < a`, every boundary class `δᵢ` lies in `eff`,
and `eff` contains a positive-boundary class of slope `< 7`, the class `7λ - δ₀` is big on
`(amp, eff)`. -/
theorem seven_lambda_sub_deltaZero_isBigOn_of_cornalbaHarris {g : ℕ}
    {amp eff : ConvexCone ℚ (CurveModuliPicQ g)}
    (hCH : ∀ a : ℚ, a • hodgeClass g - totalBoundaryClass g ∈ amp ↔ 11 < a)
    (hδ : ∀ i : Fin (g / 2 + 1), boundaryClass g i ∈ eff)
    (hD : ∃ D ∈ eff, D.HasPositiveBoundary ∧ D.curveDivisorSlope < 7) :
    amp.IsBigOn eff ((7 : ℚ) • hodgeClass g - boundaryClass g 0) := by
  have hκ : mumfordKappaOne g ∈ amp := by
    rw [mumfordKappaOne_def]; exact (hCH 12).mpr (by norm_num)
  exact seven_lambda_sub_deltaZero_isBigOn hκ hδ hD

/-- **Non-ampleness and slope of Teixidor's theta-null class** ($g \ge 3$): for any cone `amp`
on which `ellipticTailDeg` is strictly positive, `teixidorThetaNullClass g ∉ amp` and its slope
equals $(2^g + 1) / 2^{g - 3}$. -/
theorem teixidorThetaNullClass_not_mem_amp_and_slope {g : ℕ} (hg : 3 ≤ g)
    {amp : ConvexCone ℚ (CurveModuliPicQ g)}
    (hell : ∀ H ∈ amp, 0 < ellipticTailDeg (by omega : 2 ≤ g) H) :
    teixidorThetaNullClass g ∉ amp ∧
      (teixidorThetaNullClass g).curveDivisorSlope =
        ((2 : ℚ) ^ g + 1) / (2 : ℚ) ^ (g - 3) := by
  refine ⟨fun hamp ↦ ?_, curveDivisorSlope_teixidorThetaNullClass hg⟩
  have hpos := hell _ hamp
  rw [ellipticTailDeg_teixidorThetaNullClass hg] at hpos
  exact lt_irrefl 0 hpos

/-- **Non-ampleness and slope of Harris--Mumford's odd-genus Brill--Noether class** ($m \ge 3$):
for any cone `amp` on `CurveModuliPicQ (2 * m - 1)` on which `ellipticTailDeg` is strictly
positive, `harrisMumfordBrillNoetherClass m ∉ amp` and its slope equals
`brillNoetherSlope (2 * m - 1)`. -/
theorem harrisMumfordBrillNoetherClass_not_mem_amp_and_slope {m : ℕ} (hm : 3 ≤ m)
    {amp : ConvexCone ℚ (CurveModuliPicQ (2 * m - 1))}
    (hell : ∀ H ∈ amp, 0 < ellipticTailDeg (by omega : 2 ≤ 2 * m - 1) H) :
    harrisMumfordBrillNoetherClass m ∉ amp ∧
      (harrisMumfordBrillNoetherClass m).curveDivisorSlope =
        brillNoetherSlope (2 * m - 1) := by
  refine ⟨fun hamp ↦ ?_, curveDivisorSlope_harrisMumfordBrillNoetherClass hm⟩
  have hpos := hell _ hamp
  rw [ellipticTailDeg_harrisMumfordBrillNoetherClass hm] at hpos
  exact lt_irrefl 0 hpos

/-- **Witness (explicit pointed Cornalba--Harris cones, under standard Lean axioms)**: for every
$g \ge 2$, the explicit cones `{D | 0 < ellipticTailDeg hg D ∧ 0 < D.lambdaCoeff}` and
`{D | 0 < D.lambdaCoeff ∨ (D.lambdaCoeff = 0 ∧ ∀ i, D.boundaryNegCoeff i ≤ 0)}` satisfy
`a • λ - δ ∈ amp ↔ 11 < a`, strict elliptic-tail positivity on `amp`, `amp ≤ eff`, `0 ∈ eff`,
pointedness, boundary effectiveness, and Teixidor effectivity. -/
theorem exists_explicit_pointed_cornalbaHarris_cones {g : ℕ} (hg : 2 ≤ g) :
    ∃ amp eff : ConvexCone ℚ (CurveModuliPicQ g),
      (∀ a : ℚ, a • hodgeClass g - totalBoundaryClass g ∈ amp ↔ 11 < a) ∧
      (∀ H ∈ amp, 0 < ellipticTailDeg hg H) ∧
      amp ≤ eff ∧ (0 : CurveModuliPicQ g) ∈ eff ∧
      (∀ D ∈ eff, -D ∈ eff → D = 0) ∧
      (∀ i : Fin (g / 2 + 1), boundaryClass g i ∈ eff) ∧
      (3 ≤ g → teixidorThetaNullClass g ∈ eff) := by
  let amp : ConvexCone ℚ (CurveModuliPicQ g) :=
    { carrier := {D | 0 < ellipticTailDeg hg D ∧ 0 < D.lambdaCoeff}
      smul_mem' c hc D hD := ⟨by rw [map_smul]; exact mul_pos hc hD.1,
        by simpa using mul_pos hc hD.2⟩
      add_mem' D₁ h₁ D₂ h₂ := ⟨by rw [map_add]; exact add_pos h₁.1 h₂.1,
        by simpa using add_pos h₁.2 h₂.2⟩ }
  let eff : ConvexCone ℚ (CurveModuliPicQ g) :=
    { carrier := {D | 0 < D.lambdaCoeff ∨ (D.lambdaCoeff = 0 ∧ ∀ i, D.boundaryNegCoeff i ≤ 0)}
      smul_mem' c hc D hD := by
        rcases hD with hpos | ⟨h0, hle⟩
        · exact .inl (by simpa using mul_pos hc hpos)
        · exact .inr ⟨by simp [h0], fun i ↦ by
            simpa using mul_nonpos_of_nonneg_of_nonpos hc.le (hle i)⟩
      add_mem' D₁ h₁ D₂ h₂ := by
        rcases h₁ with h1 | ⟨h10, h1le⟩ <;> rcases h₂ with h2 | ⟨h20, h2le⟩
        · exact .inl (by simpa using add_pos h1 h2)
        · exact .inl (by simp only [CurveModuliPicQ.add_lambdaCoeff, h20, add_zero]; exact h1)
        · exact .inl (by simp only [CurveModuliPicQ.add_lambdaCoeff, h10, zero_add]; exact h2)
        · exact .inr ⟨by simp [h10, h20], fun i ↦ by simpa using add_nonpos (h1le i) (h2le i)⟩ }
  refine ⟨amp, eff, fun a ↦ ?_, fun _ hD ↦ hD.1, fun _ hD ↦ .inl hD.2,
    .inr ⟨rfl, fun _ ↦ le_rfl⟩, fun D hD hneg ↦ ?_, fun i ↦ ?_, fun _ ↦ .inl ?_⟩
  · change (0 < ellipticTailDeg hg (a • hodgeClass g - totalBoundaryClass g) ∧
      0 < (a • hodgeClass g - totalBoundaryClass g).lambdaCoeff) ↔ 11 < a
    rw [ellipticTailDeg_smul_hodgeClass_sub_totalBoundaryClass]
    simp only [sub_pos, CurveModuliPicQ.sub_lambdaCoeff, CurveModuliPicQ.smul_lambdaCoeff,
      hodgeClass_lambdaCoeff, mul_one, totalBoundaryClass_lambdaCoeff, sub_zero,
      and_iff_left_iff_imp]
    intro h; linarith
  · rcases hD with h1 | ⟨h10, h1le⟩ <;> rcases hneg with h2 | ⟨h20, h2le⟩
    · simp at h2; linarith
    · simp at h20; linarith
    · simp at h2; linarith
    · ext i
      · exact h10
      · simp only [CurveModuliPicQ.zero_boundaryNegCoeff]
        have hbi : -D.boundaryNegCoeff i ≤ 0 := h2le i
        linarith [h1le i]
  · refine .inr ⟨by simp, fun j ↦ ?_⟩
    simp only [boundaryClass_boundaryNegCoeff]; split_ifs <;> norm_num
  · rw [teixidorThetaNullClass_lambdaCoeff]; positivity

/-- **Base case (elliptic-tail separation, under standard Lean axioms)**: `ellipticTailDeg` is
positive on $\kappa_1 = 12\lambda - \delta$ and vanishes on `teixidorThetaNullClass g` ($g \ge 3$)
and `harrisMumfordBrillNoetherClass m` ($m \ge 3$). -/
theorem ellipticTailDeg_kappaOne_pos_and_classical_zero {g m : ℕ} (hg : 3 ≤ g) (hm : 3 ≤ m) :
    0 < ellipticTailDeg (by omega : 2 ≤ g) (mumfordKappaOne g) ∧
      ellipticTailDeg (by omega : 2 ≤ g) (teixidorThetaNullClass g) = 0 ∧
      ellipticTailDeg (by omega : 2 ≤ 2 * m - 1) (harrisMumfordBrillNoetherClass m) = 0 :=
  ⟨by rw [ellipticTailDeg_mumfordKappaOne]; norm_num,
   ellipticTailDeg_teixidorThetaNullClass hg,
   ellipticTailDeg_harrisMumfordBrillNoetherClass hm⟩

/-- **Sharpness counterexample (Cornalba--Harris threshold $a = 11$, under standard Lean axioms)**:
for $a \le 11$, `ellipticTailDeg hg (a • λ - δ) ≤ 0` (vanishing at $a = 11$). -/
theorem cornalbaHarris_threshold_eleven_sharp {g : ℕ} (hg : 2 ≤ g) {a : ℚ} (ha : a ≤ 11) :
    ellipticTailDeg hg (a • hodgeClass g - totalBoundaryClass g) ≤ 0 ∧
      ellipticTailDeg hg ((11 : ℚ) • hodgeClass g - totalBoundaryClass g) = 0 := by
  rw [ellipticTailDeg_smul_hodgeClass_sub_totalBoundaryClass,
    ellipticTailDeg_smul_hodgeClass_sub_totalBoundaryClass]
  exact ⟨by linarith, by norm_num⟩

/-- **Sharpness counterexample (small-slope threshold, under standard Lean axioms)**: for
$1 \le m \le 7$, `¬ farkasPetriSlope m < 7`, for $m \le 6$ one has
`7 ≤ brillNoetherSlope (2 * m - 1)`, and `brillNoetherSlope 11 = 7`. -/
theorem farkas_small_slope_threshold_sharp {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    ¬ farkasPetriSlope m < 7 ∧ (m ≤ 6 → 7 ≤ brillNoetherSlope (2 * m - 1)) ∧
      brillNoetherSlope 11 = 7 := by
  refine ⟨by rw [farkasPetriSlope_lt_seven_iff hm1]; omega, fun hm6 ↦ ?_, ?_⟩
  · rw [brillNoetherSlope_def]
    have hcast : ((2 * m - 1 : ℕ) : ℚ) + 1 = 2 * (m : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hcast]
    have hm_le : (m : ℚ) ≤ 6 := by exact_mod_cast hm6
    have hm_pos : (0 : ℚ) < 2 * (m : ℚ) := by positivity
    have h1 : (1 : ℚ) ≤ 12 / (2 * (m : ℚ)) := (le_div_iff₀ hm_pos).mpr (by linarith)
    linarith
  · rw [brillNoetherSlope_def]; norm_num

/-- **Cover-degree- and scale-independent Khosla--Farkas slope elimination** (under standard Lean
axioms): scaling the normalized Khosla--Farkas Chern classes by the Castelnuovo /
Kempf--Kleiman--Laksov cover degree $\beta = N_{\mathrm{KKL}}(g, r, d) > 0$ yields a slope
depending solely on $v / u$ and the normalized classes. -/
theorem khoslaFarkas_weighted_slope_independent_of_coverDeg (r s : ℕ) :
    let β : ℚ := kempfKleimanLaksovNumber (khoslaGenus r s) r (khoslaDegree r s)
    let pushE : ℚ × ℚ := β • khoslaNormalizedPushChernE r s
    let pushF : ℚ × ℚ := β • khoslaNormalizedPushChernF r s
    0 < β ∧
      ∀ (D : CurveModuliPicQ (khoslaGenus r s)),
        (∀ i, D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i) →
        ∀ {u v : ℚ}, 0 < u →
        partialRestrict (khoslaGenus r s) D = u • pushF - v • pushE →
        D.curveDivisorSlope =
          (khoslaNormalizedPushChernF r s - (v / u) • khoslaNormalizedPushChernE r s).1 /
            (khoslaNormalizedPushChernF r s - (v / u) • khoslaNormalizedPushChernE r s).2 := by
  intro β pushE pushF
  have hβ : 0 < β := by
    dsimp only [β]
    rw [kempfKleimanLaksovNumber_def]
    exact Nat.cast_pos.mpr (rectBrillNoetherNumber_pos _ _)
  refine ⟨hβ, fun D hle {u v} hu hres ↦ ?_⟩
  apply curveDivisorSlope_of_khosla_weighted_partial hle hβ hu
  rw [hres, smul_sub, smul_comm u β, smul_comm v β]

/-- **Farkas--Popa genus-$10$ slope witness** (under standard Lean axioms): at $(r, s) = (4, 2)$,
there exists a class `D : CurveModuliPicQ 10` realizing the Castelnuovo-scaled equal-rank Koszul
partial class $\beta \cdot \mathrm{khoslaEqualRankKoszulPartial}(4, 2)$
($\beta = N_{\mathrm{KKL}}(10, 4, 12)$) with positive boundary and slope
$7 < \frac{78}{11} = s_{\mathrm{BN}}(10)$. -/
theorem khoslaFarkas_equalRank_farkasPopa_genusTen :
    let β : ℚ := kempfKleimanLaksovNumber (khoslaGenus 4 2) 4 (khoslaDegree 4 2)
    ∃ D : CurveModuliPicQ 10,
      D.HasPositiveBoundary ∧
        (∀ i, D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i) ∧
        partialRestrict 10 D = β • khoslaEqualRankKoszulPartial 4 2 ∧
        D.curveDivisorSlope = 7 ∧
        D.curveDivisorSlope < brillNoetherSlope 10 := by
  intro β
  have hβ : 0 < β := by
    dsimp only [β]
    rw [kempfKleimanLaksovNumber_def]
    exact Nat.cast_pos.mpr (rectBrillNoetherNumber_pos _ _)
  let D : CurveModuliPicQ 10 := ⟨7 * β, fun _ ↦ β⟩
  have hmin : ∀ i : Fin (10 / 2 + 1), D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i :=
    fun _ ↦ le_rfl
  have hDpos : D.HasPositiveBoundary := fun _ ↦ hβ
  have hres : partialRestrict 10 D = β • khoslaEqualRankKoszulPartial 4 2 := by
    rw [khoslaEqualRankKoszulPartial_four_two]
    ext <;> simp [D, mul_comm]
  have hsl : D.curveDivisorSlope = 7 := by
    rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le hmin]
    simp [D, hβ.ne']
  have hlt : D.curveDivisorSlope < brillNoetherSlope 10 := by
    rw [hsl, ← farkasPopa_genus10_slope_lt_brillNoetherSlope.1]
    exact farkasPopa_genus10_slope_lt_brillNoetherSlope.2
  exact ⟨D, hDpos, hmin, hres, hsl, hlt⟩

/-- **Sharpness counterexample (degenerating Khosla denominators at $g \le 2$, under standard Lean
axioms)**: at $(0, 1)$ ($g = 1$) and $(1, 1)$ ($g = 2$), `khoslaNormalizedPushB 0 1` and
`khoslaNormalizedPushA 1 1` clamp to `(0, 0)`. -/
theorem khoslaNormalizedPush_degenerate_low_genus :
    khoslaGenus 0 1 = 1 ∧ khoslaNormalizedPushB 0 1 = (0, 0) ∧
      khoslaGenus 1 1 = 2 ∧ khoslaNormalizedPushA 1 1 = (0, 0) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · ext <;> simp [khoslaNormalizedPushB_def]
  · ext <;> simp [khoslaNormalizedPushA_def]

end CornalbaHarrisConeConsequences

end PaperLib.AlgebraicGeometry.Moduli
