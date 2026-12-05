module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KazhdanLusztigPolynomial.BruhatKernel
public import PaperLib.RepresentationTheory.KazhdanLusztig.Antispherical

import TauCeti.GroupTheory.Coxeter.ChainProperty

/-!
# Deodhar Parabolic Hecke Modules, Bar Involution, and Soergel $R$-Laurent Polynomials

For any Coxeter system `cs : CoxeterSystem M W`, any standard parabolic subset `J : Set B`
(finite or infinite $W_J$), and Deodhar's parameters $x \in \{-1, q\}$
(`CoxeterSystem.ParabolicKLType`), this module develops:

1. The parameter type `ParabolicKLType` with duality involution, Soergel eigenvalues
   $e_{-1} = v^{-1}$ and $e_q = -v$, quadratic Hecke relations, and polynomial weights.
2. The length-graded locally finite Bruhat order on `cs.MinCosetRep J` (`OrderBot`,
   `LocallyFiniteOrder`, `GradeMinOrder ℕ`, scoped in `CoxeterSystem.Parabolic`, and covering
   characterization).
3. The parabolic Hecke projection `parabolicHeckeProj`, parabolic bar involution
   `parabolicHeckeBar`, and parabolic Soergel $R$-Laurent polynomials `parabolicSoergelRPoly`
   with their coset-sum expansion, bar-inversion duality, and orthogonality identity.

## Main declarations

* `CoxeterSystem.ParabolicKLType`, `CoxeterSystem.ParabolicKLType.dual`,
  `CoxeterSystem.ParabolicKLType.soergelEigenvalue`, `CoxeterSystem.ParabolicKLType.rPolyWeight`,
  `CoxeterSystem.ParabolicKLType.recurrenceFactor`.
* `CoxeterSystem.minCosetRepBruhatIic`, `CoxeterSystem.minCosetRepBruhatIcc`,
  `CoxeterSystem.instOrderBotMinCosetRep`, `CoxeterSystem.instLocallyFiniteOrderMinCosetRep`,
  `CoxeterSystem.minCosetRep_covBy_iff`, `CoxeterSystem.instGradeMinOrderNatMinCosetRep`.
* `CoxeterSystem.parabolicHeckeProj`, `CoxeterSystem.parabolicHeckeBar`,
  `CoxeterSystem.parabolicSoergelRPoly`, `CoxeterSystem.parabolicSoergelRPoly_eq_sum`,
  `CoxeterSystem.invert_parabolicSoergelRPoly`,
  `CoxeterSystem.sum_parabolicSoergelRPoly_mul_invert`.
-/

public section

open CoxeterSystem Finset LaurentPolynomial PaperLib
open scoped Polynomial

namespace CoxeterSystem

/-! ### 1. Deodhar Parabolic Parameter `ParabolicKLType` -/
section ParabolicKLType
/-- Deodhar's parabolic Kazhdan--Lusztig parameter $x \in \{-1, q\}$: spherical ($x = -1$,
eigenvalue $v^{-1}$) and antispherical ($x = q$, eigenvalue $-v$). -/
inductive ParabolicKLType where
  /-- Spherical / $x = -1$ parameter (Soergel eigenvalue $v^{-1}$). -/ | negOne
  /-- Antispherical / $x = q$ parameter (Soergel eigenvalue $-v$). -/ | q
  deriving DecidableEq, Repr

namespace ParabolicKLType
/-- Duality involution exchanging Deodhar's two parabolic parameters $-1 \leftrightarrow q$. -/
def dual : ParabolicKLType → ParabolicKLType | .negOne => .q | .q => .negOne

@[simp, grind =] theorem dual_negOne : ParabolicKLType.negOne.dual = .q := (rfl)

@[simp, grind =] theorem dual_q : ParabolicKLType.q.dual = .negOne := (rfl)

@[simp, grind =] theorem dual_dual (x : ParabolicKLType) : x.dual.dual = x := by cases x <;> rfl

/-- Soergel Hecke eigenvalue $e_x \in \mathbb{Z}[v, v^{-1}]$: $e_{-1} = v^{-1}$, $e_q = -v$. -/
noncomputable def soergelEigenvalue : ParabolicKLType → LaurentPolynomial ℤ
  | .negOne => LaurentPolynomial.T (-1) | .q => -LaurentPolynomial.T 1

@[simp, grind =] theorem soergelEigenvalue_negOne :
    ParabolicKLType.negOne.soergelEigenvalue = LaurentPolynomial.T (-1) := (rfl)

@[simp, grind =] theorem soergelEigenvalue_q :
    ParabolicKLType.q.soergelEigenvalue = -LaurentPolynomial.T 1 := (rfl)

/-- Quadratic Hecke relation $e_x^2 = (v^{-1} - v) e_x + 1$ for $x \in \{-1, q\}$. -/
theorem soergelEigenvalue_mul_self (x : ParabolicKLType) :
    x.soergelEigenvalue * x.soergelEigenvalue =
      IwahoriHeckeAlgebra.soergelParam ℤ * x.soergelEigenvalue + 1 := by
  cases x <;> simp only [soergelEigenvalue, IwahoriHeckeAlgebra.soergelParam_def,
    sub_mul, mul_neg, neg_mul, neg_neg, ← LaurentPolynomial.T_add] <;> norm_num

/-- Bar-inversion formula $\overline{e_x} = e_x - (v^{-1} - v)$ for $x \in \{-1, q\}$. -/
theorem invert_soergelEigenvalue (x : ParabolicKLType) :
    invert x.soergelEigenvalue = x.soergelEigenvalue - IwahoriHeckeAlgebra.soergelParam ℤ := by
  cases x <;> simp [soergelEigenvalue, IwahoriHeckeAlgebra.soergelParam_def]; abel

/-- Bar-inversion negates and dualizes the eigenvalue: $\overline{e_x} = -e_{x^\vee}$. -/
theorem invert_soergelEigenvalue_eq_neg_dual (x : ParabolicKLType) :
    invert x.soergelEigenvalue = -x.dual.soergelEigenvalue := by
  cases x <;> simp [soergelEigenvalue, dual]

/-- Polynomial weight $-x \in \mathbb{Z}[q]$ in $R^{J, x}_{u, v}$: $1$ or $-q$. -/
noncomputable def rPolyWeight : ParabolicKLType → ℤ[X] | .negOne => 1 | .q => -Polynomial.X

@[simp, grind =] theorem rPolyWeight_negOne : ParabolicKLType.negOne.rPolyWeight = 1 := (rfl)

@[simp, grind =] theorem rPolyWeight_q : ParabolicKLType.q.rPolyWeight = -Polynomial.X := (rfl)

/-- Substitution bridge $(-x)|_{q = v^2} = v \cdot e_x$ in $\mathbb{Z}[v, v^{-1}]$. -/
theorem eval₂_T_two_rPolyWeight (x : ParabolicKLType) :
    Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ) x.rPolyWeight = T 1 * x.soergelEigenvalue := by
  cases x <;> simp only [rPolyWeight, soergelEigenvalue, Polynomial.eval₂_one, Polynomial.eval₂_neg,
    Polynomial.eval₂_X, mul_neg, ← T_add] <;> norm_num

/-- Non-minimal recurrence factor $q - 1 - x \in \mathbb{Z}[q]$: $q$ or $-1$. -/
noncomputable def recurrenceFactor : ParabolicKLType → ℤ[X] | .negOne => Polynomial.X | .q => -1

@[simp, grind =] theorem recurrenceFactor_negOne :
    ParabolicKLType.negOne.recurrenceFactor = Polynomial.X := (rfl)

@[simp, grind =] theorem recurrenceFactor_q : ParabolicKLType.q.recurrenceFactor = -1 := (rfl)
end ParabolicKLType
end ParabolicKLType

/-! ### 2. Graded Locally Finite Bruhat Order on `cs.MinCosetRep J` -/
section MinCosetRepGraded
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Finite principal lower Bruhat ideal $\{u \in W^J \mid u \le v\}$ in `cs.MinCosetRep J`. -/
noncomputable def minCosetRepBruhatIic (J : Set B) (v : cs.MinCosetRep J) :
    Finset (cs.MinCosetRep J) :=
  @Finset.subtype W (cs.IsMinimalCosetRep J) (Classical.decPred _)
    (PaperLib.CoxeterSystem.bruhatIicFinset cs v.1)

/-- Definitional expansion of `cs.minCosetRepBruhatIic`. -/
lemma minCosetRepBruhatIic_def (J : Set B) [DecidablePred (cs.IsMinimalCosetRep J)]
    (v : cs.MinCosetRep J) : cs.minCosetRepBruhatIic J v =
      (PaperLib.CoxeterSystem.bruhatIicFinset cs v.1).subtype (cs.IsMinimalCosetRep J) := by
  ext; simp [minCosetRepBruhatIic]

@[simp, grind =] theorem mem_minCosetRepBruhatIic_iff {J : Set B} {u v : cs.MinCosetRep J} :
    u ∈ cs.minCosetRepBruhatIic J v ↔ u ≤ v := by simp [minCosetRepBruhatIic]

/-- Finite closed Bruhat interval $\{z \in W^J \mid u \le z \le v\}$ in `cs.MinCosetRep J`. -/
noncomputable def minCosetRepBruhatIcc (J : Set B) (u v : cs.MinCosetRep J) :
    Finset (cs.MinCosetRep J) :=
  @Finset.subtype W (cs.IsMinimalCosetRep J) (Classical.decPred _) (cs.bruhatIccFinset u.1 v.1)

/-- Definitional expansion of `cs.minCosetRepBruhatIcc`. -/
lemma minCosetRepBruhatIcc_def (J : Set B) [DecidablePred (cs.IsMinimalCosetRep J)]
    (u v : cs.MinCosetRep J) : cs.minCosetRepBruhatIcc J u v =
      (cs.bruhatIccFinset u.1 v.1).subtype (cs.IsMinimalCosetRep J) := by
  ext; simp [minCosetRepBruhatIcc]

@[simp, grind =] theorem mem_minCosetRepBruhatIcc_iff {J : Set B} {u v z : cs.MinCosetRep J} :
    z ∈ cs.minCosetRepBruhatIcc J u v ↔ u ≤ z ∧ z ≤ v := by simp [minCosetRepBruhatIcc]

/-- `cs.minCosetRepOne J` is the bottom element of `cs.MinCosetRep J` (scoped in
`CoxeterSystem.Parabolic`). -/
@[instance_reducible] def instOrderBotMinCosetRep (J : Set B) : OrderBot (cs.MinCosetRep J) where
  bot := cs.minCosetRepOne J; bot_le := cs.minCosetRepOne_le

/-- Unconditional local finiteness of the Bruhat order on `cs.MinCosetRep J` (scoped in
`CoxeterSystem.Parabolic`). -/
@[instance_reducible] noncomputable def instLocallyFiniteOrderMinCosetRep (J : Set B) :
    LocallyFiniteOrder (cs.MinCosetRep J) :=
  @LocallyFiniteOrder.ofIcc _ _ (Classical.decEq _) (cs.minCosetRepBruhatIcc J)
    fun _ _ _ ↦ cs.mem_minCosetRepBruhatIcc_iff
namespace Parabolic
attribute [scoped instance] CoxeterSystem.instOrderBotMinCosetRep
attribute [scoped instance] CoxeterSystem.instLocallyFiniteOrderMinCosetRep
end Parabolic
section
open scoped CoxeterSystem.Parabolic
/-- The underlying Coxeter group element of `⊥ : cs.MinCosetRep J` is `1`. -/
theorem coe_bot_minCosetRep (J : Set B) : ((⊥ : cs.MinCosetRep J) : W) = 1 := (rfl)

/-- Closed interval `Finset.Icc` in `cs.MinCosetRep J` equals `cs.minCosetRepBruhatIcc J`. -/
theorem Icc_minCosetRep {J : Set B} (u v : cs.MinCosetRep J) :
    Finset.Icc u v = cs.minCosetRepBruhatIcc J u v := (rfl)
end
/-- Covering characterization on `cs.MinCosetRep J`: $u \lessdot v \iff u \le v \wedge
\ell(u) + 1 = \ell(v)$. -/
theorem minCosetRep_covBy_iff {J : Set B} {u v : cs.MinCosetRep J} :
    u ⋖ v ↔ u ≤ v ∧ cs.length u.1 + 1 = cs.length v.1 := by
  have hcov : u ⋖ v ↔ cs.MinimalCosetRepCovBy J u.1 v.1 :=
    ⟨fun h ↦ ⟨u.2, v.2, (cs.minCosetRep_le_iff).mp h.le, fun heq ↦ h.ne (Subtype.ext heq),
        fun z hz huz hzv ↦ by
          by_cases hzu : z = u.1; · exact Or.inl hzu
          · by_cases hzv' : z = v.1; · exact Or.inr hzv'
            · exact absurd ((cs.minCosetRep_lt_iff (u := ⟨z, hz⟩) (w := v)).mpr ⟨hzv, hzv'⟩)
                (h.2 ((cs.minCosetRep_lt_iff (u := u) (w := ⟨z, hz⟩)).mpr ⟨huz, Ne.symm hzu⟩))⟩,
      fun h ↦ ⟨(cs.minCosetRep_lt_iff).mpr ⟨h.bruhatLE, h.ne⟩, fun z huz hzv ↦ by
        have h1 := (cs.minCosetRep_lt_iff).mp huz; have h2 := (cs.minCosetRep_lt_iff).mp hzv
        rcases h.eq_or_eq z.1 z.2 h1.1 h2.1 with heq | heq
        exacts [h1.2 heq.symm, h2.2 heq]⟩⟩
  rw [hcov, cs.minimalCosetRepCovBy_iff, cs.minCosetRep_le_iff]; simp only [u.2, v.2, true_and]
section
open scoped CoxeterSystem.Parabolic
/-- `ℕ`-grading of `cs.MinCosetRep J` by Coxeter length, with minimum grade `0` at `⊥ = 1`
(scoped in `CoxeterSystem.Parabolic`). -/
@[instance_reducible] noncomputable def instGradeMinOrderNatMinCosetRep (J : Set B) :
    GradeMinOrder ℕ (cs.MinCosetRep J) where
  grade u := cs.length u.1
  grade_strictMono _ _ huv :=
    let h := (cs.minCosetRep_lt_iff).mp huv; h.1.length_lt_of_ne h.2
  covBy_grade _ _ hcov := Order.covBy_iff_add_one_eq.mpr (cs.minCosetRep_covBy_iff.mp hcov).2
  isMin_grade u hu := by rw [hu.eq_bot, coe_bot_minCosetRep, cs.length_one]; exact isMin_bot
end
namespace Parabolic
attribute [scoped instance] CoxeterSystem.instGradeMinOrderNatMinCosetRep
end Parabolic
section
open scoped CoxeterSystem.Parabolic
/-- `ℕ`-grade of an element of `cs.MinCosetRep J` is its Coxeter length. -/
theorem grade_nat_minCosetRep {J : Set B} (u : cs.MinCosetRep J) :
    grade ℕ u = cs.length u.1 := (rfl)

/-- `ℤ`-grade of an element of `cs.MinCosetRep J` is its integer-cast Coxeter length. -/
theorem grade_int_minCosetRep {J : Set B} (u : cs.MinCosetRep J) :
    grade ℤ u = (cs.length u.1 : ℤ) := (rfl)

/-- Relative rank in `cs.MinCosetRep J` equals $\ell(v) - \ell(u)$. -/
theorem relRank_minCosetRep {J : Set B} (u v : cs.MinCosetRep J) :
    IncidenceAlgebra.relRank u v = cs.length v.1 - cs.length u.1 := by
  rw [IncidenceAlgebra.relRank_def, grade_int_minCosetRep, grade_int_minCosetRep]; omega
end
end MinCosetRepGraded

/-! ### 3. Parabolic Hecke Projection, Bar Involution & Parabolic Soergel $R$-Laurent Polynomials -/
section ParabolicHeckeProjAndBar
open IwahoriHeckeAlgebra (SoergelHeckeAlgebra soergelParam soergelParam_def basisTw coe_basisTw Tw
  Tw_wordProd Tw_mul_Tw Tw_mul_T_of_not_isRightDescent Tw_mul_T_of_isRightDescent span_range_Tw
  klHeckeBar klHeckeBar_T klHeckeBar_smul klHeckeBar_klHeckeBar)
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma minimalCosetRep_mul_of_mem_parabolic {J : Set B} {u z : W}
    (hu : cs.IsMinimalCosetRep J u) (hz : z ∈ cs.parabolic J) : cs.minimalCosetRep J (u * z) = u :=
  (cs.eq_minimalCosetRep_iff.mpr ⟨hu, by simpa [mul_assoc] using inv_mem hz⟩).symm

private lemma basisTw_sum_eq (h : SoergelHeckeAlgebra M ℤ) (s : Finset W)
    (hs : ∀ z, (basisTw (soergelParam ℤ) cs).repr h z ≠ 0 → z ∈ s) :
    h = ∑ z ∈ s, (basisTw (soergelParam ℤ) cs).repr h z • Tw (soergelParam ℤ) cs z := by
  classical
  refine (basisTw (soergelParam ℤ) cs).repr.injective (Finsupp.ext fun u ↦ ?_)
  rw [map_sum, Finset.sum_apply']
  simp_rw [map_smul, ← coe_basisTw, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' s u]; split_ifs with hu <;> [rfl; exact not_imp_comm.mp (hs u) hu]

/-- Parabolic Hecke projection $\pi_{J, x} : \mathcal{H}_{\mathbb{Z}[v, v^{-1}]}(W) \to
\bigoplus_{u \in W^J} \mathbb{Z}[v, v^{-1}] N_u$ sending $T_{u z} \mapsto e_x^{\ell(z)} N_u$. -/
noncomputable def parabolicHeckeProj (J : Set B) (x : ParabolicKLType) :
    SoergelHeckeAlgebra M ℤ →ₗ[LaurentPolynomial ℤ] (cs.MinCosetRep J →₀ LaurentPolynomial ℤ) :=
  (basisTw (soergelParam ℤ) cs).constr ℤ fun w ↦
    x.soergelEigenvalue ^ (cs.length w - cs.length (cs.minimalCosetRep J w)) •
      Finsupp.single ⟨cs.minimalCosetRep J w, cs.isMinimalCosetRep_minimalCosetRep J w⟩ 1

/-- Evaluation of `cs.parabolicHeckeProj` on a Matsumoto basis element $T_w$. -/
theorem parabolicHeckeProj_Tw (J : Set B) (x : ParabolicKLType) (w : W) :
    cs.parabolicHeckeProj J x (Tw (soergelParam ℤ) cs w) =
      x.soergelEigenvalue ^ (cs.length w - cs.length (cs.minimalCosetRep J w)) •
        Finsupp.single ⟨cs.minimalCosetRep J w, cs.isMinimalCosetRep_minimalCosetRep J w⟩ 1 := by
  rw [parabolicHeckeProj, ← coe_basisTw, Module.Basis.constr_basis]

/-- On a minimal coset representative $u \in W^J$, $\pi_{J, x}(T_u) = N_u$. -/
theorem parabolicHeckeProj_Tw_of_isMinimalCosetRep {J : Set B} (x : ParabolicKLType) {u : W}
    (hu : cs.IsMinimalCosetRep J u) :
    cs.parabolicHeckeProj J x (Tw (soergelParam ℤ) cs u) = Finsupp.single ⟨u, hu⟩ 1 := by
  rw [cs.parabolicHeckeProj_Tw]; have hrep := hu.minimalCosetRep_eq cs
  rw [show (⟨cs.minimalCosetRep J u, cs.isMinimalCosetRep_minimalCosetRep J u⟩ :
    cs.MinCosetRep J) = ⟨u, hu⟩ from Subtype.ext hrep, hrep, Nat.sub_self, pow_zero, one_smul]

/-- Factorization $\pi_{J, x}(T_{u z}) = e_x^{\ell(z)} N_u$ for $u \in W^J$ and $z \in W_J$. -/
theorem parabolicHeckeProj_Tw_mul_of_mem_parabolic {J : Set B} (x : ParabolicKLType) {u : W}
    (hu : cs.IsMinimalCosetRep J u) {z : W} (hz : z ∈ cs.parabolic J) :
    cs.parabolicHeckeProj J x (Tw (soergelParam ℤ) cs (u * z)) =
      x.soergelEigenvalue ^ cs.length z • Finsupp.single ⟨u, hu⟩ 1 := by
  rw [cs.parabolicHeckeProj_Tw]; have hrep := cs.minimalCosetRep_mul_of_mem_parabolic hu hz
  rw [show (⟨cs.minimalCosetRep J (u * z), cs.isMinimalCosetRep_minimalCosetRep J (u * z)⟩ :
      cs.MinCosetRep J) = ⟨u, hu⟩ from Subtype.ext hrep, hrep,
    cs.length_mul_of_isMinimalCosetRep hu hz, Nat.add_sub_cancel_left]

/-- Right parabolic eigen-property: $\pi_{J, x}(h \cdot T_j) = e_x \cdot \pi_{J, x}(h)$ for
$j \in J$. -/
theorem parabolicHeckeProj_mul_T_of_mem {J : Set B} (x : ParabolicKLType)
    (h : SoergelHeckeAlgebra M ℤ) {j : B} (hj : j ∈ J) :
    cs.parabolicHeckeProj J x (h * IwahoriHeckeAlgebra.T M (soergelParam ℤ) j) =
      x.soergelEigenvalue • cs.parabolicHeckeProj J x h := by
  refine LinearMap.congr_fun ((basisTw (soergelParam ℤ) cs).ext (f₁ :=
    (cs.parabolicHeckeProj J x).comp (LinearMap.mulRight _ (IwahoriHeckeAlgebra.T M _ j)))
    (f₂ := x.soergelEigenvalue • cs.parabolicHeckeProj J x) fun w ↦ ?_) h
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, coe_basisTw]
  set u : cs.MinCosetRep J := ⟨cs.minimalCosetRep J w, cs.isMinimalCosetRep_minimalCosetRep J w⟩
  have hrep : cs.minimalCosetRep J (w * cs.simple j) = u.1 :=
    cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr
      (by simpa [mul_assoc] using inv_mem (cs.simple_mem_parabolic hj))
  have hsub : (⟨cs.minimalCosetRep J (w * cs.simple j),
      cs.isMinimalCosetRep_minimalCosetRep J (w * cs.simple j)⟩ : cs.MinCosetRep J) = u :=
    Subtype.ext hrep
  have huw : cs.length u.1 ≤ cs.length w := (cs.minimalCosetRep_bruhatLE J w).length_le
  have huwj : cs.length u.1 ≤ cs.length (w * cs.simple j) := by
    rw [show u.1 = cs.minimalCosetRep J (w * cs.simple j) from hrep.symm]
    exact (cs.minimalCosetRep_bruhatLE J (w * cs.simple j)).length_le
  by_cases hd : cs.IsRightDescent w j
  · have hlen := cs.isRightDescent_iff.mp hd; set k := cs.length (w * cs.simple j) - cs.length u.1
    rw [Tw_mul_T_of_isRightDescent cs hd, map_add, map_smul, cs.parabolicHeckeProj_Tw,
      cs.parabolicHeckeProj_Tw, hsub, hrep, show cs.length w - cs.length u.1 = k + 1 by omega,
      smul_smul, smul_smul, ← add_smul, pow_succ', ← mul_assoc, ← add_one_mul,
      ← x.soergelEigenvalue_mul_self, mul_assoc, ← pow_succ']
  · have hlen := cs.not_isRightDescent_iff.mp hd
    rw [Tw_mul_T_of_not_isRightDescent cs hd, cs.parabolicHeckeProj_Tw, cs.parabolicHeckeProj_Tw,
      hsub, hrep, show cs.length (w * cs.simple j) - cs.length u.1 =
        cs.length w - cs.length u.1 + 1 by omega, smul_smul, pow_succ']

/-- Right parabolic eigen-property for bar-inverted generators:
$\pi_{J, x}(h \cdot \overline{T_j}) = \overline{e_x} \cdot \pi_{J, x}(h)$ for $j \in J$. -/
theorem parabolicHeckeProj_mul_klHeckeBar_T_of_mem {J : Set B} (x : ParabolicKLType)
    (h : SoergelHeckeAlgebra M ℤ) {j : B} (hj : j ∈ J) :
    cs.parabolicHeckeProj J x (h * klHeckeBar M ℤ (IwahoriHeckeAlgebra.T M (soergelParam ℤ) j)) =
      invert x.soergelEigenvalue • cs.parabolicHeckeProj J x h := by
  rw [klHeckeBar_T, mul_add, ← Algebra.commutes, ← Algebra.smul_def, map_add, map_smul,
    cs.parabolicHeckeProj_mul_T_of_mem x h hj, ← add_smul,
    show (T 1 - T (-1) : LaurentPolynomial ℤ) = -soergelParam ℤ by rw [soergelParam_def, neg_sub],
    ← sub_eq_add_neg, ← x.invert_soergelEigenvalue]

/-- Right parabolic eigen-property for bar-inverted parabolic basis elements:
$\pi_{J, x}(h \cdot \overline{T_z}) = \overline{e_x}^{\ell(z)} \cdot \pi_{J, x}(h)$ for
$z \in W_J$. -/
theorem parabolicHeckeProj_mul_klHeckeBar_Tw_of_mem_parabolic {J : Set B} (x : ParabolicKLType)
    (h : SoergelHeckeAlgebra M ℤ) {z : W} (hz : z ∈ cs.parabolic J) :
    cs.parabolicHeckeProj J x (h * klHeckeBar M ℤ (Tw (soergelParam ℤ) cs z)) =
      invert x.soergelEigenvalue ^ cs.length z • cs.parabolicHeckeProj J x h := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hz
  rw [Tw_wordProd cs hred, hred.eq]; clear hred hz
  induction ω generalizing h with
  | nil => simp
  | cons j η ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ← mul_assoc, List.length_cons]
    rw [ih _ (fun a ha ↦ hωJ a (List.mem_cons_of_mem j ha)),
      cs.parabolicHeckeProj_mul_klHeckeBar_T_of_mem x h (hωJ j List.mem_cons_self), smul_smul,
      pow_succ]

/-- Bar involution on `cs.MinCosetRep J →₀ LaurentPolynomial ℤ`, sending
$c \cdot N_u \mapsto \overline{c} \cdot \pi_{J, x}(\overline{T_u})$. -/
noncomputable def parabolicHeckeBar (J : Set B) (x : ParabolicKLType)
    (f : cs.MinCosetRep J →₀ LaurentPolynomial ℤ) : cs.MinCosetRep J →₀ LaurentPolynomial ℤ :=
  f.sum fun u c ↦
    invert c • cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs u.1))

/-- Definitional expansion of `cs.parabolicHeckeBar`. -/
lemma parabolicHeckeBar_def (J : Set B) (x : ParabolicKLType)
    (f : cs.MinCosetRep J →₀ LaurentPolynomial ℤ) :
    cs.parabolicHeckeBar J x f = f.sum fun u c ↦
      invert c • cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs u.1)) := (rfl)

@[simp, grind =] theorem parabolicHeckeBar_single (J : Set B) (x : ParabolicKLType)
    (u : cs.MinCosetRep J) (c : LaurentPolynomial ℤ) :
    cs.parabolicHeckeBar J x (Finsupp.single u c) =
      invert c • cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs u.1)) :=
  Finsupp.sum_single_index (by simp)

@[simp, grind =] theorem parabolicHeckeBar_zero (J : Set B) (x : ParabolicKLType) :
    cs.parabolicHeckeBar J x 0 = 0 := Finsupp.sum_zero_index

/-- Additivity of `cs.parabolicHeckeBar`. -/
theorem parabolicHeckeBar_add (J : Set B) (x : ParabolicKLType)
    (f g : cs.MinCosetRep J →₀ LaurentPolynomial ℤ) :
    cs.parabolicHeckeBar J x (f + g) = cs.parabolicHeckeBar J x f + cs.parabolicHeckeBar J x g :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [map_add, add_smul]

/-- Bar-semilinearity of `cs.parabolicHeckeBar`. -/
theorem parabolicHeckeBar_smul (J : Set B) (x : ParabolicKLType) (r : LaurentPolynomial ℤ)
    (f : cs.MinCosetRep J →₀ LaurentPolynomial ℤ) :
    cs.parabolicHeckeBar J x (r • f) = invert r • cs.parabolicHeckeBar J x f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [smul_add, cs.parabolicHeckeBar_add, cs.parabolicHeckeBar_add, smul_add, h₁, h₂]
  | single u c =>
    rw [Finsupp.smul_single, smul_eq_mul, cs.parabolicHeckeBar_single, cs.parabolicHeckeBar_single,
      map_mul, smul_smul]

/-- Intertwining $\overline{\pi_{J, x}(h)} = \pi_{J, x}(\overline{h})$ for all $h$. -/
theorem parabolicHeckeBar_parabolicHeckeProj (J : Set B) (x : ParabolicKLType)
    (h : SoergelHeckeAlgebra M ℤ) :
    cs.parabolicHeckeBar J x (cs.parabolicHeckeProj J x h) =
      cs.parabolicHeckeProj J x (klHeckeBar M ℤ h) := by
  have hmem : h ∈ Submodule.span (LaurentPolynomial ℤ)
      (Set.range (Tw (soergelParam ℤ) cs : W → SoergelHeckeAlgebra M ℤ)) := by
    rw [span_range_Tw]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w, rfl⟩ := hw; set u := cs.minimalCosetRep J w
    have hu := cs.isMinimalCosetRep_minimalCosetRep J w
    have hz : u⁻¹ * w ∈ cs.parabolic J := by
      simpa [u] using inv_mem (cs.inv_mul_minimalCosetRep_mem J w)
    rw [show w = u * (u⁻¹ * w) by simp, cs.parabolicHeckeProj_Tw_mul_of_mem_parabolic x hu hz,
      cs.parabolicHeckeBar_smul, cs.parabolicHeckeBar_single, map_pow, map_one, one_smul,
      ← Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep hu hz), map_mul,
      cs.parabolicHeckeProj_mul_klHeckeBar_Tw_of_mem_parabolic x _ hz]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, cs.parabolicHeckeBar_add, map_add, map_add, h₁, h₂]
  | smul _ _ _ h₁ => rw [map_smul, cs.parabolicHeckeBar_smul, klHeckeBar_smul, map_smul, h₁]

/-- `cs.parabolicHeckeBar J x` is an involution. -/
@[simp, grind =] theorem parabolicHeckeBar_involutive (J : Set B) (x : ParabolicKLType)
    (f : cs.MinCosetRep J →₀ LaurentPolynomial ℤ) :
    cs.parabolicHeckeBar J x (cs.parabolicHeckeBar J x f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [cs.parabolicHeckeBar_add, cs.parabolicHeckeBar_add, h₁, h₂]
  | single u c =>
    have hs : Finsupp.single u c = cs.parabolicHeckeProj J x (c • Tw (soergelParam ℤ) cs u.1) := by
      rw [map_smul, cs.parabolicHeckeProj_Tw_of_isMinimalCosetRep x u.2, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [hs, cs.parabolicHeckeBar_parabolicHeckeProj, cs.parabolicHeckeBar_parabolicHeckeProj,
      klHeckeBar_klHeckeBar]

/-- Parabolic Soergel $R$-Laurent polynomial $r^{J, x}_{u, v}(v) := [N_u](\overline{N_v})$. -/
noncomputable def parabolicSoergelRPoly (J : Set B) (x : ParabolicKLType)
    (u v : cs.MinCosetRep J) : LaurentPolynomial ℤ :=
  cs.parabolicHeckeBar J x (Finsupp.single v 1) u

/-- Definitional expansion of `cs.parabolicSoergelRPoly`. -/
lemma parabolicSoergelRPoly_def (J : Set B) (x : ParabolicKLType) (u v : cs.MinCosetRep J) :
    cs.parabolicSoergelRPoly J x u v = cs.parabolicHeckeBar J x (Finsupp.single v 1) u := (rfl)

/-- Coset-sum expansion of `cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw _ cs t)) u`. -/
theorem parabolicHeckeProj_klHeckeBar_Tw_apply {J : Set B} (x : ParabolicKLType)
    [DecidablePred (· ∈ cs.parabolic J)] (u : cs.MinCosetRep J) (t : W) :
    cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs t)) u =
      ∑ y ∈ (cs.bruhatIccFinset u.1 t).filter (fun y ↦ u.1⁻¹ * y ∈ cs.parabolic J),
        x.soergelEigenvalue ^ (cs.length y - cs.length u.1) * cs.soergelRPoly ℤ y t := by
  classical
  have hexp : klHeckeBar M ℤ (Tw (soergelParam ℤ) cs t) =
      ∑ y ∈ PaperLib.CoxeterSystem.bruhatIicFinset cs t,
        cs.soergelRPoly ℤ y t • Tw (soergelParam ℤ) cs y := by
    have h0 := cs.basisTw_sum_eq (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs t))
      (PaperLib.CoxeterSystem.bruhatIicFinset cs t)
      fun y hy ↦ cs.mem_bruhatIicFinset_iff.mpr
        (not_imp_comm.mp (cs.soergelRPoly_eq_zero_of_not_bruhatLE ℤ) (by rwa [cs.soergelRPoly_def]))
    simpa only [← cs.soergelRPoly_def] using h0
  rw [hexp, map_sum, Finset.sum_apply']
  simp_rw [map_smul, cs.parabolicHeckeProj_Tw, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  have hsub : (cs.bruhatIccFinset u.1 t).filter (fun y ↦ u.1⁻¹ * y ∈ cs.parabolic J) ⊆
      PaperLib.CoxeterSystem.bruhatIicFinset cs t := fun y hy ↦
    cs.mem_bruhatIicFinset_iff.mpr (cs.mem_bruhatIccFinset_iff.mp (Finset.mem_filter.mp hy).1).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hrep : cs.minimalCosetRep J y = u.1 :=
      (cs.eq_minimalCosetRep_iff.mpr ⟨u.2, by simpa using inv_mem (Finset.mem_filter.mp hy).2⟩).symm
    rw [ite_eq_left (Subtype.ext hrep), hrep, mul_comm]
  · intro y hyt hnot; refine ite_eq_right fun hst ↦ hnot ?_
    have hmem : u.1⁻¹ * y ∈ cs.parabolic J := by
      simpa using inv_mem (cs.eq_minimalCosetRep_iff.mp (congrArg Subtype.val hst).symm).2
    exact Finset.mem_filter.mpr ⟨cs.mem_bruhatIccFinset_iff.mpr
      ⟨by simpa using u.2.bruhatLE_mul cs hmem, cs.mem_bruhatIicFinset_iff.mp hyt⟩, hmem⟩

/-- Evaluation of `cs.parabolicSoergelRPoly J x u v` via `parabolicHeckeProj` and `klHeckeBar`. -/
theorem parabolicSoergelRPoly_eq_proj_klHeckeBar_Tw {J : Set B} (x : ParabolicKLType)
    (u v : cs.MinCosetRep J) : cs.parabolicSoergelRPoly J x u v =
      cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs v.1)) u := by
  rw [parabolicSoergelRPoly_def, parabolicHeckeBar_single, map_one, one_smul]

/-- Coset-sum expansion of `cs.parabolicSoergelRPoly` in terms of `cs.soergelRPoly`. -/
theorem parabolicSoergelRPoly_eq_sum {J : Set B} (x : ParabolicKLType)
    [DecidablePred (· ∈ cs.parabolic J)] (u v : cs.MinCosetRep J) :
    cs.parabolicSoergelRPoly J x u v =
      ∑ y ∈ (cs.bruhatIccFinset u.1 v.1).filter (fun y ↦ u.1⁻¹ * y ∈ cs.parabolic J),
        x.soergelEigenvalue ^ (cs.length y - cs.length u.1) * cs.soergelRPoly ℤ y v.1 := by
  rw [parabolicSoergelRPoly_eq_proj_klHeckeBar_Tw]
  exact cs.parabolicHeckeProj_klHeckeBar_Tw_apply x u v.1

/-- Support vanishing $r^{J, x}_{u, v}(v) = 0$ whenever $u \not\le v$. -/
theorem parabolicSoergelRPoly_eq_zero_of_not_le {J : Set B} (x : ParabolicKLType)
    {u v : cs.MinCosetRep J} (huv : ¬u ≤ v) : cs.parabolicSoergelRPoly J x u v = 0 := by
  classical
  rw [cs.parabolicSoergelRPoly_eq_sum,
    cs.bruhatIccFinset_eq_empty_of_not_bruhatLE ((cs.minCosetRep_le_iff).not.mp huv)]; simp

@[simp, grind =] theorem parabolicSoergelRPoly_self {J : Set B} (x : ParabolicKLType)
    (v : cs.MinCosetRep J) : cs.parabolicSoergelRPoly J x v v = 1 := by
  classical
  rw [cs.parabolicSoergelRPoly_eq_sum, cs.bruhatIccFinset_self, Finset.filter_singleton,
    ite_eq_left (by simp), Finset.sum_singleton]; simp

/-- Bar-inversion duality $\overline{r^{J, x}_{u, v}(v)} = (-1)^{\ell(v) - \ell(u)}
r^{J, x^\vee}_{u, v}(v)$. -/
theorem invert_parabolicSoergelRPoly {J : Set B} (x : ParabolicKLType) (u v : cs.MinCosetRep J) :
    invert (cs.parabolicSoergelRPoly J x u v) =
      (-1 : ℤ) ^ (cs.length v.1 - cs.length u.1) • cs.parabolicSoergelRPoly J x.dual u v := by
  classical
  rw [cs.parabolicSoergelRPoly_eq_sum, cs.parabolicSoergelRPoly_eq_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨huy, hyv⟩ := cs.mem_bruhatIccFinset_iff.mp (Finset.mem_filter.mp hy).1
  have hl1 := huy.length_le; have hl2 := hyv.length_le
  rw [map_mul, map_pow, x.invert_soergelEigenvalue_eq_neg_dual, cs.invert_soergelRPoly ℤ hyv,
    neg_pow, zsmul_eq_mul, zsmul_eq_mul, show cs.length v.1 - cs.length u.1 =
      (cs.length y - cs.length u.1) + (cs.length v.1 - cs.length y) by omega, pow_add]
  push_cast; ring

/-- **Parabolic Soergel bar-orthogonality**:
$\sum_{u \le z \le v} r^{J, x}_{u, z}(v) \overline{r^{J, x}_{z, v}(v)} = \delta_{u, v}$. -/
theorem sum_parabolicSoergelRPoly_mul_invert {J : Set B} (x : ParabolicKLType)
    [DecidableEq (cs.MinCosetRep J)] (u v : cs.MinCosetRep J) :
    ∑ z ∈ cs.minCosetRepBruhatIcc J u v,
        cs.parabolicSoergelRPoly J x u z * invert (cs.parabolicSoergelRPoly J x z v) =
      if u = v then 1 else 0 := by
  set f := cs.parabolicHeckeBar J x (Finsupp.single v 1)
  have hinv := congrArg (fun g : cs.MinCosetRep J →₀ LaurentPolynomial ℤ ↦ g u)
    (cs.parabolicHeckeBar_involutive J x (Finsupp.single v 1))
  change (cs.parabolicHeckeBar J x f) u = (Finsupp.single v (1 : LaurentPolynomial ℤ)) u at hinv
  rw [parabolicHeckeBar_def, Finsupp.sum, Finset.sum_apply'] at hinv
  have h1 : ∑ z ∈ f.support,
        (invert (f z) • cs.parabolicHeckeProj J x (klHeckeBar M ℤ (Tw (soergelParam ℤ) cs z.1))) u =
      ∑ z ∈ cs.minCosetRepBruhatIic J v,
        cs.parabolicSoergelRPoly J x u z * invert (cs.parabolicSoergelRPoly J x z v) :=
    (Finset.sum_subset (fun z hz ↦ cs.mem_minCosetRepBruhatIic_iff.mpr (not_imp_comm.mp
        (cs.parabolicSoergelRPoly_eq_zero_of_not_le x) (Finsupp.mem_support_iff.mp hz)))
      fun z _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, map_zero, zero_smul, Finsupp.zero_apply]).trans <|
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Finsupp.smul_apply, smul_eq_mul, mul_comm,
          cs.parabolicSoergelRPoly_eq_proj_klHeckeBar_Tw]; rfl
  have h2 : ∑ z ∈ cs.minCosetRepBruhatIcc J u v,
        cs.parabolicSoergelRPoly J x u z * invert (cs.parabolicSoergelRPoly J x z v) =
      ∑ z ∈ cs.minCosetRepBruhatIic J v,
        cs.parabolicSoergelRPoly J x u z * invert (cs.parabolicSoergelRPoly J x z v) :=
    Finset.sum_subset (fun z hz ↦ cs.mem_minCosetRepBruhatIic_iff.mpr
        (cs.mem_minCosetRepBruhatIcc_iff.mp hz).2) fun z hzv hnot ↦ by
      rw [cs.parabolicSoergelRPoly_eq_zero_of_not_le x fun huz ↦
          hnot (cs.mem_minCosetRepBruhatIcc_iff.mpr ⟨huz, cs.mem_minCosetRepBruhatIic_iff.mp hzv⟩),
        zero_mul]
  rw [h2, ← h1, hinv, Finsupp.single_apply]; by_cases huv : u = v <;> simp [huv, eq_comm]
end ParabolicHeckeProjAndBar

end CoxeterSystem

end
