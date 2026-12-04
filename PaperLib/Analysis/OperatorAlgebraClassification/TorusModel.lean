module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusPVExact
public import PaperLib.Analysis.OperatorAlgebraClassification.ElliottClassification
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

/-!
# Iterated Crossed-Product Model of Noncommutative Tori

Constructs the concrete iterated crossed-product model `TorusModel n θ` of the $n$-dimensional
noncommutative torus $A_\theta$ for any real matrix $\theta \in M_n(\mathbb{R})$, proves its
universal property (for alternating $\theta$), constructs its canonical vector-state trace
`torusTrace n θ`, proves via finite cyclic gauge-averaging that every tracial state on
`TorusModel n θ` induces the same $K_0$-trace homomorphism as `torusTrace n θ`, and proves
Elliott's $K_0$- and $K_1$-rank theorem for `TorusModel n θ`.

## Main declarations

- **Iterated crossed-product model**: `CStarAlgebra.TorusHilbert`, `CStarAlgebra.TorusPack`,
  `CStarAlgebra.TorusModel`, `CStarAlgebra.torusRep`, `CStarAlgebra.torusGen`,
  `CStarAlgebra.torusGauge`, `CStarAlgebra.torusGen_twist`, `CStarAlgebra.torusModel_ext`,
  `CStarAlgebra.torusModel_exists_lift`, `CStarAlgebra.nonempty_starAlgEquiv_torusModel`.
- **Monomials & canonical trace**: `CStarAlgebra.torusMonomial`, `CStarAlgebra.torusMonomial_dense`,
  `CStarAlgebra.torusVacuum`, `CStarAlgebra.torusTrace`, `CStarAlgebra.torusTrace_isTracialState`,
  `CStarAlgebra.torusTrace_monomial_eq_zero`, `CStarAlgebra.k0TraceHom_eq_torusTrace`.
- **Elliott $K$-theory rank**: `CStarAlgebra.torusGauge_k0_eq_id`,
  `CStarAlgebra.torusGauge_k1_eq_id`, `CStarAlgebra.torusModel_k0_k1_equiv`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 1: Phase Functions, Matrix Restrictions, and Recursive `TorusModel` -/

section TorusModelSection

/-- Exponential phase $\exp(2\pi i r)$ for $r \in \mathbb{R}$. -/
noncomputable def torusPhase (r : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r)
/-- The exponential phase at $0$ equals $1$. -/
@[simp] lemma torusPhase_zero : torusPhase 0 = 1 := by simp [torusPhase]
/-- Additivity of the real parameter in `torusPhase`. -/
lemma torusPhase_add (r s : ℝ) : torusPhase (r + s) = torusPhase r * torusPhase s := by
  simp only [torusPhase, Complex.ofReal_add, mul_add, Complex.exp_add]
/-- Negating the real parameter conjugates `torusPhase`. -/
lemma torusPhase_neg (r : ℝ) : torusPhase (-r) = star (torusPhase r) := by
  rw [torusPhase, torusPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]; ring
/-- Every unital $*$-homomorphism between unital $C^*$-algebras is $1$-Lipschitz, hence
continuous. -/
lemma continuous_starAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) : Continuous φ :=
  LipschitzWith.continuous (K := 1) fun x y ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _)
/-- Right unitarity of `torusPhase r`. -/
lemma torusPhase_mul_star (r : ℝ) : torusPhase r * star (torusPhase r) = 1 := by
  rw [← torusPhase_neg, ← torusPhase_add, add_neg_cancel, torusPhase_zero]
/-- Left unitarity of `torusPhase r`. -/
lemma star_mul_torusPhase (r : ℝ) : star (torusPhase r) * torusPhase r = 1 := by
  rw [← torusPhase_neg, ← torusPhase_add, neg_add_cancel, torusPhase_zero]
/-- Every `torusPhase r` has unit modulus. -/
@[simp] lemma norm_torusPhase (r : ℝ) : ‖torusPhase r‖ = 1 := by simp [torusPhase, Complex.norm_exp]
/-- Continuity of `torusPhase : ℝ → ℂ`. -/
lemma continuous_torusPhase : Continuous torusPhase :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
/-- `torusPhase` evaluates to $1$ on integers. -/
lemma torusPhase_int (m : ℤ) : torusPhase (m : ℝ) = 1 := by
  rw [torusPhase, Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
/-- Integer powers of `torusPhase r` scale the phase parameter by the exponent. -/
lemma torusPhase_zpow (r : ℝ) (k : ℤ) : torusPhase r ^ k = torusPhase ((k : ℝ) * r) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ (by rw [torusPhase]; exact Complex.exp_ne_zero _), ih, ← torusPhase_add]
    congr 1; push_cast; ring
  | pred m ih =>
    rw [zpow_sub_one₀ (by rw [torusPhase]; exact Complex.exp_ne_zero _), ih]
    have hinv : (torusPhase r)⁻¹ = torusPhase (-r) :=
      inv_eq_of_mul_eq_one_right (by rw [← torusPhase_add, add_neg_cancel, torusPhase_zero])
    rw [hinv, ← torusPhase_add]; congr 1; push_cast; ring
/-- Unitary scalar $\exp(2\pi i r) \cdot u$ in a unital $C^*$-algebra. -/
noncomputable def phaseSmulUnitary {A : Type*} [CStarAlgebra A] (r : ℝ) (u : unitary A) :
    unitary A :=
  ⟨torusPhase r • (u : A),
    by rw [star_smul, smul_mul_smul_comm, star_mul_torusPhase, one_smul,
      Unitary.star_mul_self_of_mem u.2],
    by rw [star_smul, smul_mul_smul_comm, torusPhase_mul_star, one_smul,
      Unitary.mul_star_self_of_mem u.2]⟩
/-- Underlying algebra element of `phaseSmulUnitary r u`. -/
@[simp] lemma coe_phaseSmulUnitary {A : Type*} [CStarAlgebra A] (r : ℝ) (u : unitary A) :
    (phaseSmulUnitary r u : A) = torusPhase r • (u : A) := rfl
/-- Leading $n \times n$ principal submatrix of an $(n+1) \times (n+1)$ matrix. -/
def torusSubMat {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦ θ i.castSucc j.castSucc
/-- Last-row off-diagonal entries $j \mapsto \theta_{n, j}$ ($j < n$). -/
def torusLastRow {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j ↦ θ (Fin.last n) j.castSucc
/-- The leading principal submatrix of an alternating matrix is alternating. -/
lemma torusSubMat_isAlternating {n : ℕ} {θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hθ : θ.IsAlternating) : (torusSubMat θ).IsAlternating := hθ.submatrix Fin.castSucc
/-- Scalar multiplication commutes with taking the leading principal submatrix. -/
lemma torusSubMat_smul {n : ℕ} (t : ℝ) (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    torusSubMat (t • θ) = t • torusSubMat θ := rfl
/-- Scalar multiplication commutes with extracting the last row. -/
lemma torusLastRow_smul {n : ℕ} (t : ℝ) (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    torusLastRow (t • θ) = t • torusLastRow θ := rfl

/-- Bundled Hilbert-space data for the recursive $\ell^2(\mathbb{Z}^n)$ carrier. -/
structure TorusHilbertPack : Type 1 where
  /-- Carrier type of the Hilbert space. -/
  carrier : Type
  /-- Normed additive commutative group structure on `carrier`. -/
  instNorm : NormedAddCommGroup carrier
  /-- Complex inner product space structure on `carrier`. -/
  instInner : InnerProductSpace ℂ carrier
  /-- Completeness of `carrier`. -/
  instComplete : CompleteSpace carrier
/-- Recursive construction of $\ell^2(\mathbb{Z}^n)$ with its Hilbert-space structure. -/
noncomputable abbrev torusHilbertPack (n : ℕ) : TorusHilbertPack :=
  Nat.rec ⟨ℂ, inferInstance, inferInstance, inferInstance⟩
    (fun _ prev ↦ let _ := prev.instNorm; let _ := prev.instInner; let _ := prev.instComplete
      ⟨HilbertZ prev.carrier, inferInstance, inferInstance, inferInstance⟩) n
/-- Recursive Hilbert space $\ell^2(\mathbb{Z}^n)$ for the $n$-dimensional torus model. -/
abbrev TorusHilbert (n : ℕ) : Type := (torusHilbertPack n).carrier
/-- Canonical `NormedAddCommGroup` instance on `TorusHilbert n`. -/
noncomputable instance instNormedAddCommGroupTorusHilbert (n : ℕ) :
    NormedAddCommGroup (TorusHilbert n) := (torusHilbertPack n).instNorm
/-- Canonical complex `InnerProductSpace` instance on `TorusHilbert n`. -/
noncomputable instance instInnerProductSpaceTorusHilbert (n : ℕ) :
    InnerProductSpace ℂ (TorusHilbert n) := (torusHilbertPack n).instInner
/-- Canonical `CompleteSpace` instance on `TorusHilbert n`. -/
noncomputable instance instCompleteSpaceTorusHilbert (n : ℕ) :
    CompleteSpace (TorusHilbert n) := (torusHilbertPack n).instComplete
/-- Bundled recursive data for the iterated crossed-product model of $A_\theta$. -/
structure TorusPack (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) : Type 1 where
  /-- Carrier type of the model algebra. -/
  carrier : Type
  /-- C*-algebra structure on `carrier`. -/
  instCStar : CStarAlgebra carrier
  /-- Partial order on `carrier`. -/
  instOrder : PartialOrder carrier
  /-- Star-ordered ring structure on `carrier`. -/
  instStarOrder : StarOrderedRing carrier
  /-- Faithful Hilbert-space representation of `carrier`. -/
  rep : carrier →⋆ₐ[ℂ] (TorusHilbert n →L[ℂ] TorusHilbert n)
  /-- Faithfulness (injectivity) of `rep`. -/
  rep_inj : Function.Injective rep
  /-- Canonical generating unitaries of $A_\theta$. -/
  gen : Fin n → unitary carrier
  /-- Gauge automorphism action of $\mathbb{R}^n$ on `carrier`. -/
  gauge : (Fin n → ℝ) → (carrier ≃⋆ₐ[ℂ] carrier)
  /-- The gauge automorphism at parameter $0$ is the identity. -/
  gauge_zero : ∀ x, gauge 0 x = x
  /-- Additivity of the gauge action in its parameter. -/
  gauge_add : ∀ r s x, gauge (r + s) x = gauge r (gauge s x)
  /-- Action of `gauge` on the generating unitaries by `torusPhase`. -/
  gauge_gen : ∀ r j, gauge r (gen j : carrier) = torusPhase (r j) • (gen j : carrier)
  /-- Strong continuity of the gauge action on `carrier`. -/
  gauge_cont : ∀ x, Continuous fun r : Fin n → ℝ ↦ gauge r x
/-- Base case $n = 0$: $\mathbb{C}$ acting by left multiplication on $\mathbb{C}$. -/
noncomputable def torusPackZero (θ : Matrix (Fin 0) (Fin 0) ℝ) : TorusPack 0 θ where
  carrier := ℂ
  instCStar := inferInstance
  instOrder := inferInstance
  instStarOrder := inferInstance
  rep :=
    { toFun := fun c ↦ c • ContinuousLinearMap.id ℂ ℂ
      map_one' := ContinuousLinearMap.ext_ring (by simp)
      map_mul' := fun a b ↦ ContinuousLinearMap.ext_ring (by simp [mul_comm])
      map_zero' := ContinuousLinearMap.ext_ring (by simp)
      map_add' := fun a b ↦ ContinuousLinearMap.ext_ring (by simp)
      commutes' := fun c ↦ ContinuousLinearMap.ext_ring (by simp [Algebra.algebraMap_eq_smul_one])
      map_star' := fun c ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        intro x y; change ⟪star c * x, y⟫_ℂ = ⟪x, c * y⟫_ℂ
        simp only [RCLike.inner_apply, Complex.star_def, map_mul, starRingEnd_self_apply]; ring }
  rep_inj := fun a b hab ↦ by simpa using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hab
  gen := Fin.elim0
  gauge := fun _ ↦ StarAlgEquiv.refl ℂ ℂ
  gauge_zero := fun _ ↦ rfl
  gauge_add := fun _ _ _ ↦ rfl
  gauge_gen := fun _ j ↦ j.elim0
  gauge_cont := fun _ ↦ continuous_const
/-- Covariance relation for lifting the gauge action across one crossed-product step. -/
lemma torusPackSucc_cov {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1) → ℝ) (a : C) :
    (phaseSmulUnitary (r (Fin.last n)) (CrossedProductZ.shift rep (gauge (torusLastRow θ))) :
        CrossedProductZ rep (gauge (torusLastRow θ))) *
        ((CrossedProductZ.incl rep (gauge (torusLastRow θ))).comp
          (gauge (fun j ↦ r j.castSucc)).toStarAlgHom) a =
      ((CrossedProductZ.incl rep (gauge (torusLastRow θ))).comp
        (gauge (fun j ↦ r j.castSucc)).toStarAlgHom) (gauge (torusLastRow θ) a) *
        (phaseSmulUnitary (r (Fin.last n)) (CrossedProductZ.shift rep (gauge (torusLastRow θ))) :
          CrossedProductZ rep (gauge (torusLastRow θ))) := by
  let α := gauge (torusLastRow θ)
  change (torusPhase (r (Fin.last n)) • (CrossedProductZ.shift rep α : CrossedProductZ rep α)) *
      CrossedProductZ.incl rep α (gauge (fun j ↦ r j.castSucc) a) =
    CrossedProductZ.incl rep α (gauge (fun j ↦ r j.castSucc) (α a)) *
      (torusPhase (r (Fin.last n)) • (CrossedProductZ.shift rep α : CrossedProductZ rep α))
  rw [smul_mul_assoc, mul_smul_comm, CrossedProductZ.shift_mul_incl]
  congr 2; dsimp only [α]; rw [← hga, ← hga, add_comm]
/-- Gauge endomorphism for the crossed-product induction step. -/
noncomputable def torusPackSuccGaugeHom {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1) → ℝ) :
    CrossedProductZ rep (gauge (torusLastRow θ)) →⋆ₐ[ℂ]
      CrossedProductZ rep (gauge (torusLastRow θ)) :=
  CrossedProductZ.lift hrep (gauge (torusLastRow θ))
    ((CrossedProductZ.incl rep (gauge (torusLastRow θ))).comp
      (gauge (fun j ↦ r j.castSucc)).toStarAlgHom)
    (phaseSmulUnitary (r (Fin.last n)) (CrossedProductZ.shift rep (gauge (torusLastRow θ))))
    (torusPackSucc_cov gauge hga θ r)
/-- The inductive-step gauge endomorphism at parameter $0$ is the identity homomorphism. -/
lemma torusPackSuccGaugeHom_zero {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hg0 : ∀ x, gauge 0 x = x)
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    torusPackSuccGaugeHom hrep gauge hga θ 0 = StarAlgHom.id ℂ _ :=
  CrossedProductZ.ext_of_generators rep (gauge (torusLastRow θ))
    (fun a ↦ by
      rw [torusPackSuccGaugeHom, CrossedProductZ.lift_incl]
      exact congrArg (CrossedProductZ.incl rep (gauge (torusLastRow θ))) (hg0 a))
    (by rw [torusPackSuccGaugeHom, CrossedProductZ.lift_shift, coe_phaseSmulUnitary, Pi.zero_apply,
      torusPhase_zero, one_smul]; rfl)
/-- Composition of inductive-step gauge endomorphisms corresponds to addition of parameters. -/
lemma torusPackSuccGaugeHom_add {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r s : Fin (n + 1) → ℝ) :
    (torusPackSuccGaugeHom hrep gauge hga θ r).comp (torusPackSuccGaugeHom hrep gauge hga θ s) =
      torusPackSuccGaugeHom hrep gauge hga θ (r + s) :=
  CrossedProductZ.ext_of_generators rep (gauge (torusLastRow θ))
    (fun a ↦ by
      change torusPackSuccGaugeHom hrep gauge hga θ r
          (torusPackSuccGaugeHom hrep gauge hga θ s
            (CrossedProductZ.incl rep (gauge (torusLastRow θ)) a)) = _
      simp only [torusPackSuccGaugeHom, CrossedProductZ.lift_incl, StarAlgHom.comp_apply]
      exact congrArg (CrossedProductZ.incl rep (gauge (torusLastRow θ))) (hga _ _ a).symm)
    (by
      change torusPackSuccGaugeHom hrep gauge hga θ r
          (torusPackSuccGaugeHom hrep gauge hga θ s
            (CrossedProductZ.shift rep (gauge (torusLastRow θ)) :
              CrossedProductZ rep (gauge (torusLastRow θ)))) = _
      simp only [torusPackSuccGaugeHom, CrossedProductZ.lift_shift, coe_phaseSmulUnitary,
        map_smul, smul_smul, Pi.add_apply, torusPhase_add, mul_comm])
/-- Gauge automorphism for the crossed-product induction step. -/
noncomputable def torusPackSuccGauge {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hg0 : ∀ x, gauge 0 x = x)
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1) → ℝ) :
    CrossedProductZ rep (gauge (torusLastRow θ)) ≃⋆ₐ[ℂ]
      CrossedProductZ rep (gauge (torusLastRow θ)) where
  toFun := torusPackSuccGaugeHom hrep gauge hga θ r
  invFun := torusPackSuccGaugeHom hrep gauge hga θ (-r)
  left_inv x := by
    have h := DFunLike.congr_fun (torusPackSuccGaugeHom_add hrep gauge hga θ (-r) r) x
    rw [neg_add_cancel, torusPackSuccGaugeHom_zero hrep gauge hg0 hga θ] at h; exact h
  right_inv x := by
    have h := DFunLike.congr_fun (torusPackSuccGaugeHom_add hrep gauge hga θ r (-r)) x
    rw [add_neg_cancel, torusPackSuccGaugeHom_zero hrep gauge hg0 hga θ] at h; exact h
  map_mul' := map_mul (torusPackSuccGaugeHom hrep gauge hga θ r)
  map_add' := map_add (torusPackSuccGaugeHom hrep gauge hga θ r)
  map_smul' := map_smul (torusPackSuccGaugeHom hrep gauge hga θ r)
  map_star' := map_star (torusPackSuccGaugeHom hrep gauge hga θ r)
/-- Strong continuity of the inductive-step gauge action in its parameter. -/
lemma torusPackSuccGauge_cont {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hg0 : ∀ x, gauge 0 x = x)
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (hgc : ∀ x, Continuous fun r ↦ gauge r x)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : CrossedProductZ rep (gauge (torusLastRow θ))) :
    Continuous fun r : Fin (n + 1) → ℝ ↦
      torusPackSuccGauge hrep gauge hg0 hga θ r x := by
  have hρ : ∀ a : C, Continuous fun r : Fin (n + 1) → ℝ ↦
      ((CrossedProductZ.incl rep (gauge (torusLastRow θ))).comp
        (gauge (fun j ↦ r j.castSucc)).toStarAlgHom) a := fun a ↦
    (continuous_starAlgHom (CrossedProductZ.incl rep (gauge (torusLastRow θ)))).comp
      ((hgc a).comp (continuous_pi fun j ↦ continuous_apply j.castSucc))
  have hW : Continuous fun r : Fin (n + 1) → ℝ ↦
      (phaseSmulUnitary (r (Fin.last n)) (CrossedProductZ.shift rep (gauge (torusLastRow θ))) :
        CrossedProductZ rep (gauge (torusLastRow θ))) := by
    simp only [coe_phaseSmulUnitary]
    exact continuous_smul.comp
      ((continuous_torusPhase.comp (continuous_apply (Fin.last n))).prodMk continuous_const)
  exact CrossedProductZ.continuous_lift hrep (gauge (torusLastRow θ)) _ _
    (torusPackSucc_cov gauge hga θ) hρ hW x
/-- Inductive step helper with explicit typeclass parameters to avoid instance unfolding. -/
noncomputable def torusPackSuccAux {n : ℕ} {C : Type} [CStarAlgebra C]
    (rep : C →⋆ₐ[ℂ] (TorusHilbert n →L[ℂ] TorusHilbert n))
    (hrep : Function.Injective rep) (gen : Fin n → unitary C)
    (gauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hg0 : ∀ x, gauge 0 x = x)
    (hga : ∀ r s x, gauge (r + s) x = gauge r (gauge s x))
    (hgg : ∀ r j, gauge r (gen j : C) = torusPhase (r j) • (gen j : C))
    (hgc : ∀ x, Continuous fun r ↦ gauge r x)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : TorusPack (n + 1) θ where
  carrier := CrossedProductZ rep (gauge (torusLastRow θ))
  instCStar := inferInstance
  instOrder := inferInstance
  instStarOrder := inferInstance
  rep := CrossedProductZ.val rep (gauge (torusLastRow θ))
  rep_inj := CrossedProductZ.val_injective rep (gauge (torusLastRow θ))
  gen := Fin.snoc
    (fun j ↦ Unitary.mapStarAlgHom (CrossedProductZ.incl rep (gauge (torusLastRow θ))) (gen j))
    (CrossedProductZ.shift rep (gauge (torusLastRow θ)))
  gauge := torusPackSuccGauge hrep gauge hg0 hga θ
  gauge_zero x := DFunLike.congr_fun (torusPackSuccGaugeHom_zero hrep gauge hg0 hga θ) x
  gauge_add r s x := (DFunLike.congr_fun (torusPackSuccGaugeHom_add hrep gauge hga θ r s) x).symm
  gauge_gen r j := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact CrossedProductZ.lift_shift hrep (gauge (torusLastRow θ)) _ _
        (torusPackSucc_cov gauge hga θ r)
    · simp only [Fin.snoc_castSucc]
      change torusPackSuccGaugeHom hrep gauge hga θ r
          (CrossedProductZ.incl rep _ (gen i : C)) =
        torusPhase (r i.castSucc) • CrossedProductZ.incl rep _ (gen i : C)
      rw [torusPackSuccGaugeHom, CrossedProductZ.lift_incl]
      exact (congrArg (CrossedProductZ.incl rep (gauge (torusLastRow θ))) (hgg _ i)).trans
        (map_smul _ _ _)
  gauge_cont := torusPackSuccGauge_cont hrep gauge hg0 hga hgc θ
/-- Inductive step $n \mapsto n + 1$ via `CrossedProductZ`. -/
noncomputable def torusPackSucc {n : ℕ}
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (prev : TorusPack n (torusSubMat θ)) : TorusPack (n + 1) θ :=
  @torusPackSuccAux n prev.carrier prev.instCStar prev.rep prev.rep_inj prev.gen prev.gauge
    prev.gauge_zero prev.gauge_add prev.gauge_gen prev.gauge_cont θ
/-- Recursive construction of the concrete torus model package for every dimension $n$. -/
noncomputable def torusPack (n : ℕ) : (θ : Matrix (Fin n) (Fin n) ℝ) → TorusPack n θ :=
  Nat.rec (motive := fun n ↦ (θ : Matrix (Fin n) (Fin n) ℝ) → TorusPack n θ)
    (fun θ ↦ torusPackZero θ)
    (fun _ ih θ ↦ torusPackSucc θ (ih (torusSubMat θ))) n
/-- Concrete iterated crossed-product model $A_\theta$ for $\theta \in M_n(\mathbb{R})$. -/
abbrev TorusModel (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) : Type := (torusPack n θ).carrier
/-- Canonical `CStarAlgebra` instance on `TorusModel n θ`. -/
noncomputable instance instCStarAlgebraTorusModel (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    CStarAlgebra (TorusModel n θ) := (torusPack n θ).instCStar
/-- Canonical `PartialOrder` instance on `TorusModel n θ`. -/
noncomputable instance instPartialOrderTorusModel (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    PartialOrder (TorusModel n θ) := (torusPack n θ).instOrder
/-- Canonical `StarOrderedRing` instance on `TorusModel n θ`. -/
noncomputable instance instStarOrderedRingTorusModel (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    StarOrderedRing (TorusModel n θ) := (torusPack n θ).instStarOrder
/-- Faithful Hilbert-space representation of `TorusModel n θ` on `TorusHilbert n`. -/
noncomputable def torusRep (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    TorusModel n θ →⋆ₐ[ℂ] (TorusHilbert n →L[ℂ] TorusHilbert n) := (torusPack n θ).rep
/-- Faithfulness (injectivity) of `torusRep n θ`. -/
lemma torusRep_injective (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (torusRep n θ) := (torusPack n θ).rep_inj
/-- Canonical generating unitaries $u_0, \dots, u_{n-1}$ in `TorusModel n θ`. -/
noncomputable def torusGen (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → unitary (TorusModel n θ) := (torusPack n θ).gen
/-- Canonical gauge action $\gamma_r \in \mathrm{Aut}(\mathrm{TorusModel}\,n\,\theta)$ multiplying
$u_j \mapsto \exp(2\pi i r_j) u_j$. -/
noncomputable def torusGauge (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    TorusModel n θ ≃⋆ₐ[ℂ] TorusModel n θ := (torusPack n θ).gauge r
/-- The gauge automorphism at parameter $0$ acts as the identity. -/
@[simp] lemma torusGauge_zero (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (x : TorusModel n θ) :
    torusGauge n θ 0 x = x := (torusPack n θ).gauge_zero x
/-- Additivity of the gauge action in its parameter. -/
lemma torusGauge_add (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n → ℝ)
    (x : TorusModel n θ) :
    torusGauge n θ (r + s) x = torusGauge n θ r (torusGauge n θ s x) :=
  (torusPack n θ).gauge_add r s x
/-- Action of `torusGauge` on the $j$-th generating unitary. -/
@[simp] lemma torusGauge_gen (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (j : Fin n) :
    torusGauge n θ r (torusGen n θ j : TorusModel n θ) =
      torusPhase (r j) • (torusGen n θ j : TorusModel n θ) := (torusPack n θ).gauge_gen r j
/-- The inverse of `torusGauge n θ r` is `torusGauge n θ (-r)`. -/
lemma torusGauge_symm (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    (torusGauge n θ r).symm = torusGauge n θ (-r) :=
  StarAlgEquiv.ext fun x ↦ (torusGauge n θ r).injective (by
    change torusGauge n θ r ((torusGauge n θ r).symm x) = torusGauge n θ r (torusGauge n θ (-r) x)
    rw [(torusGauge n θ r).apply_symm_apply, ← torusGauge_add, add_neg_cancel, torusGauge_zero])
/-- Strong continuity of `torusGauge n θ` in its parameter. -/
lemma torusGauge_continuous (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (x : TorusModel n θ) :
    Continuous fun r : Fin n → ℝ ↦ torusGauge n θ r x := (torusPack n θ).gauge_cont x
/-- Definitional identification of `TorusModel (n + 1) θ` as a $\mathbb{Z}$-crossed product of
`TorusModel n (torusSubMat θ)`. -/
lemma torusModel_succ_eq (n : ℕ) (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    TorusModel (n + 1) θ =
      CrossedProductZ (torusRep n (torusSubMat θ))
        (torusGauge n (torusSubMat θ) (torusLastRow θ)) := rfl
/-- Canonical inclusion `TorusModel n (torusSubMat θ) →⋆ₐ[ℂ] TorusModel (n + 1) θ`. -/
noncomputable def torusStepIncl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    TorusModel n (torusSubMat θ) →⋆ₐ[ℂ] TorusModel (n + 1) θ :=
  CrossedProductZ.incl (torusRep n (torusSubMat θ))
    (torusGauge n (torusSubMat θ) (torusLastRow θ))
/-- Trigonometric polynomial in the top variable of `TorusModel (n + 1) θ`. -/
noncomputable def torusStepPoly {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℤ →₀ TorusModel n (torusSubMat θ)) : TorusModel (n + 1) θ :=
  CrossedProductZ.poly (torusRep n (torusSubMat θ))
    (torusGauge n (torusSubMat θ) (torusLastRow θ)) c
/-- The first $n$ generators of `TorusModel (n + 1) θ` are the images of the $n$-torus
generators under `torusStepIncl`. -/
@[simp] lemma torusGen_castSucc {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) :
    (torusGen (n + 1) θ i.castSucc : TorusModel (n + 1) θ) =
      torusStepIncl θ (torusGen n (torusSubMat θ) i : TorusModel n (torusSubMat θ)) :=
  congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ ↦ unitary (TorusModel (n + 1) θ)) _ _ i)
/-- The last generator of `TorusModel (n + 1) θ` is the crossed-product shift unitary. -/
@[simp] lemma torusGen_last {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    torusGen (n + 1) θ (Fin.last n) =
      CrossedProductZ.shift (torusRep n (torusSubMat θ))
        (torusGauge n (torusSubMat θ) (torusLastRow θ)) :=
  Fin.snoc_last (α := fun _ ↦ unitary (TorusModel (n + 1) θ))
    (CrossedProductZ.shift (torusRep n (torusSubMat θ))
      (torusGauge n (torusSubMat θ) (torusLastRow θ)))
    (fun j ↦ Unitary.mapStarAlgHom (torusStepIncl θ) (torusGen n (torusSubMat θ) j))
/-- Expansion of `torusStepPoly θ c` as a finite sum over powers of the top generator. -/
lemma torusStepPoly_eq_sum {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℤ →₀ TorusModel n (torusSubMat θ)) :
    torusStepPoly θ c = c.sum fun k a ↦
      ((torusGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusModel (n + 1) θ)) :
        TorusModel (n + 1) θ) * torusStepIncl θ a := by
  simp_rw [torusGen_last]
  exact CrossedProductZ.poly_eq_sum (torusRep n (torusSubMat θ))
    (torusGauge n (torusSubMat θ) (torusLastRow θ)) c
/-- Density of `torusStepPoly θ` in `TorusModel (n + 1) θ`. -/
lemma dense_range_torusStepPoly {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    DenseRange (torusStepPoly θ) :=
  CrossedProductZ.dense_range_poly (torusRep n (torusSubMat θ))
    (torusGauge n (torusSubMat θ) (torusLastRow θ))

/-- For alternating $\theta$, the canonical unitaries `torusGen n θ` satisfy the $\theta$-twisted
commutation relations. -/
theorem torusGen_twist : ∀ {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ},
    θ.IsAlternating → ∀ j k : Fin n,
      (torusGen n θ j : TorusModel n θ) * (torusGen n θ k : TorusModel n θ) =
        torusPhase (θ j k) •
          ((torusGen n θ k : TorusModel n θ) * (torusGen n θ j : TorusModel n θ))
  | 0, _, _, j, _ => j.elim0
  | n + 1, θ, hθ, j, k => by
    have hlast : ∀ m : Fin n,
        (torusGen (n + 1) θ (Fin.last n) : TorusModel (n + 1) θ) *
            (torusGen (n + 1) θ m.castSucc : TorusModel (n + 1) θ) =
          torusPhase (θ (Fin.last n) m.castSucc) •
            ((torusGen (n + 1) θ m.castSucc : TorusModel (n + 1) θ) *
              (torusGen (n + 1) θ (Fin.last n) : TorusModel (n + 1) θ)) := fun m ↦ by
      rw [torusGen_castSucc, torusGen_last]
      have hsh := CrossedProductZ.shift_mul_incl (torusRep n (torusSubMat θ))
        (torusGauge n (torusSubMat θ) (torusLastRow θ))
        (torusGen n (torusSubMat θ) m : TorusModel n (torusSubMat θ))
      rw [torusGauge_gen, map_smul, smul_mul_assoc] at hsh; exact hsh
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · refine Fin.lastCases ?_ hlast k
      rw [hθ.diag_eq_zero (Fin.last n), torusPhase_zero, one_smul]
    · refine Fin.lastCases ?_ (fun m ↦ ?_) k
      · have hrev := hlast i
        have hsum : θ i.castSucc (Fin.last n) + θ (Fin.last n) i.castSucc = 0 := by
          rw [hθ.apply_symm]; ring
        calc (torusGen (n + 1) θ i.castSucc : TorusModel (n + 1) θ) *
              (torusGen (n + 1) θ (Fin.last n) : TorusModel (n + 1) θ)
            = (torusPhase (θ i.castSucc (Fin.last n)) *
                torusPhase (θ (Fin.last n) i.castSucc)) •
                ((torusGen (n + 1) θ i.castSucc : TorusModel (n + 1) θ) *
                  (torusGen (n + 1) θ (Fin.last n) : TorusModel (n + 1) θ)) := by
              rw [← torusPhase_add, hsum, torusPhase_zero, one_smul]
          _ = torusPhase (θ i.castSucc (Fin.last n)) •
                ((torusGen (n + 1) θ (Fin.last n) : TorusModel (n + 1) θ) *
                  (torusGen (n + 1) θ i.castSucc : TorusModel (n + 1) θ)) := by
              rw [mul_smul, ← hrev]
      · rw [torusGen_castSucc, torusGen_castSucc, ← map_mul,
          torusGen_twist (torusSubMat_isAlternating hθ) i m, map_smul, map_mul]; rfl

/-- Uniqueness of unital $*$-homomorphisms out of `TorusModel n θ` determined on `torusGen`. -/
theorem torusModel_ext : ∀ {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {B : Type*} [CStarAlgebra B] {φ ψ : TorusModel n θ →⋆ₐ[ℂ] B},
    (∀ j : Fin n,
      φ (torusGen n θ j : TorusModel n θ) = ψ (torusGen n θ j : TorusModel n θ)) →
    φ = ψ
  | 0, _, _, _, φ, ψ, _ => StarAlgHom.ext fun c ↦ by
      let z : ℂ := c
      have hc : c = z • (1 : TorusModel 0 _) := (mul_one z).symm
      rw [hc, map_smul, map_smul, map_one, map_one]
  | n + 1, θ, B, _, φ, ψ, hgen => by
    refine CrossedProductZ.ext_of_generators
      (torusRep n (torusSubMat θ)) (torusGauge n (torusSubMat θ) (torusLastRow θ)) ?_ ?_
    · have hsub : φ.comp (torusStepIncl θ) = ψ.comp (torusStepIncl θ) :=
        torusModel_ext fun i ↦ by
          change φ (torusStepIncl θ (torusGen n (torusSubMat θ) i : _)) =
            ψ (torusStepIncl θ (torusGen n (torusSubMat θ) i : _))
          rw [← torusGen_castSucc]; exact hgen i.castSucc
      exact DFunLike.congr_fun hsub
    · rw [← torusGen_last]; exact hgen (Fin.last n)
/-- Compatibility of the gauge action with the step inclusion `torusStepIncl`. -/
lemma torusGauge_stepIncl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1) → ℝ) (a : TorusModel n (torusSubMat θ)) :
    torusGauge (n + 1) θ r (torusStepIncl θ a) =
      torusStepIncl θ (torusGauge n (torusSubMat θ) (fun i ↦ r i.castSucc) a) :=
  DFunLike.congr_fun
    (torusModel_ext
      (φ := (torusGauge (n + 1) θ r).toStarAlgHom.comp (torusStepIncl θ))
      (ψ := (torusStepIncl θ).comp
        (torusGauge n (torusSubMat θ) (fun i ↦ r i.castSucc)).toStarAlgHom)
      fun i ↦ by
        change torusGauge (n + 1) θ r (torusStepIncl θ (torusGen n (torusSubMat θ) i : _)) =
          torusStepIncl θ (torusGauge n (torusSubMat θ) (fun i ↦ r i.castSucc)
            (torusGen n (torusSubMat θ) i : _))
        rw [← torusGen_castSucc, torusGauge_gen, torusGauge_gen, map_smul,
          ← torusGen_castSucc]) a

/-- Full universe-polymorphic universal property of `TorusModel n θ`: every $\theta$-twisted
unitary family $v : \mathrm{Fin}\,n \to \mathcal{U}(B)$ in any unital $C^*$-algebra $B$ extends
uniquely to a unital $*$-homomorphism `TorusModel n θ →⋆ₐ[ℂ] B`. -/
theorem torusModel_exists_lift.{u} : ∀ {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ},
    θ.IsAlternating → ∀ {B : Type u} [CStarAlgebra B] (v : Fin n → unitary B),
      (∀ j k : Fin n, (v j : B) * (v k : B) = torusPhase (θ j k) • ((v k : B) * (v j : B))) →
      ∃ φ : TorusModel n θ →⋆ₐ[ℂ] B,
        ∀ j : Fin n, φ (torusGen n θ j : TorusModel n θ) = (v j : B)
  | 0, _, _, B, _, _, _ =>
    ⟨{ toFun := fun (c : ℂ) ↦ c • (1 : B)
       map_one' := one_smul ℂ (1 : B)
       map_mul' := fun (a b : ℂ) ↦ by rw [smul_mul_smul_comm, mul_one]; rfl
       map_zero' := zero_smul ℂ (1 : B)
       map_add' := fun (a b : ℂ) ↦ add_smul a b (1 : B)
       commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
       map_star' := fun (c : ℂ) ↦ by rw [star_smul, star_one]; rfl }, fun j ↦ j.elim0⟩
  | n + 1, θ, hθ, B, _, v, hv => by
    obtain ⟨ρ, hρ⟩ := torusModel_exists_lift (torusSubMat_isAlternating hθ)
      (fun i : Fin n ↦ v i.castSucc) (fun i j ↦ hv i.castSucc j.castSucc)
    have hcov : ∀ a : TorusModel n (torusSubMat θ),
        (v (Fin.last n) : B) * ρ a =
          ρ (torusGauge n (torusSubMat θ) (torusLastRow θ) a) * (v (Fin.last n) : B) := by
      let u : B := v (Fin.last n)
      have hu1 : star u * u = 1 := Unitary.star_mul_self_of_mem (v (Fin.last n)).2
      have hu2 : u * star u = 1 := Unitary.mul_star_self_of_mem (v (Fin.last n)).2
      let conjV : B →⋆ₐ[ℂ] B :=
        { toFun := fun b ↦ u * b * star u
          map_one' := by rw [mul_one, hu2]
          map_mul' := fun x y ↦ by
            calc u * (x * y) * star u = (u * x) * 1 * (y * star u) := by noncomm_ring
              _ = (u * x) * (star u * u) * (y * star u) := by rw [hu1]
              _ = _ := by noncomm_ring
          map_zero' := by simp
          map_add' := fun x y ↦ by noncomm_ring
          commutes' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm,
            smul_mul_assoc, mul_one, hu2]
          map_star' := fun x ↦ by rw [star_mul, star_mul, star_star, mul_assoc] }
      have heq : conjV.comp ρ =
          ρ.comp (torusGauge n (torusSubMat θ) (torusLastRow θ)).toStarAlgHom :=
        torusModel_ext fun i ↦ by
          change u * ρ (torusGen n (torusSubMat θ) i : _) * star u =
            ρ (torusGauge n (torusSubMat θ) (torusLastRow θ)
              (torusGen n (torusSubMat θ) i : _))
          rw [hρ i, torusGauge_gen, map_smul, hρ i, hv (Fin.last n) i.castSucc,
            smul_mul_assoc, mul_assoc, hu2, mul_one]; rfl
      intro a
      have ha : u * ρ a * star u = ρ (torusGauge n (torusSubMat θ) (torusLastRow θ) a) :=
        DFunLike.congr_fun heq a
      calc u * ρ a = u * ρ a * (star u * u) := by rw [hu1, mul_one]
        _ = (u * ρ a * star u) * u := by simp only [mul_assoc]
        _ = _ := by rw [ha]
    refine ⟨CrossedProductZ.lift (torusRep_injective n (torusSubMat θ))
      (torusGauge n (torusSubMat θ) (torusLastRow θ)) ρ (v (Fin.last n)) hcov, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [torusGen_last]; exact CrossedProductZ.lift_shift _ _ _ _ _
    · rw [torusGen_castSucc]; exact (CrossedProductZ.lift_incl _ _ _ _ _ _).trans (hρ i)

/-- Ordered monomial $u_0^{k_0} \cdots u_{n-1}^{k_{n-1}}$ in `TorusModel n θ`. -/
noncomputable def torusMonomial (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    TorusModel n θ :=
  ((List.ofFn fun j : Fin n ↦ (torusGen n θ j ^ k j : unitary (TorusModel n θ))).prod :
    TorusModel n θ)
/-- Definitional unfolding of `torusMonomial n θ k`. -/
lemma torusMonomial_def (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    torusMonomial n θ k =
      ((List.ofFn fun j : Fin n ↦ (torusGen n θ j ^ k j : unitary (TorusModel n θ))).prod :
        TorusModel n θ) := rfl
/-- The ordered monomial with multi-index $0$ equals $1$. -/
lemma torusMonomial_zero (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    torusMonomial n θ 0 = 1 := by
  rw [torusMonomial_def]
  exact congrArg Subtype.val (List.prod_eq_one fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; simp)
/-- Inductive factorization of an $(n+1)$-variable monomial into the $n$-torus sub-monomial
times a power of the last generator. -/
lemma torusMonomial_succ {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1) → ℤ) :
    torusMonomial (n + 1) θ k =
      torusStepIncl θ (torusMonomial n (torusSubMat θ) (fun i ↦ k i.castSucc)) *
        ((torusGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) :
          unitary (TorusModel (n + 1) θ)) : TorusModel (n + 1) θ) := by
  rw [torusMonomial_def, torusMonomial_def, List.ofFn_succ', List.prod_concat, Submonoid.coe_mul]
  congr 1
  have hmap : ∀ l : List (unitary (TorusModel n (torusSubMat θ))),
      ((l.map (Unitary.mapStarAlgHom (torusStepIncl θ))).prod : TorusModel (n + 1) θ) =
        torusStepIncl θ (l.prod : TorusModel n (torusSubMat θ)) := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul, ih]; rfl
  have hlist : (List.ofFn fun i : Fin n ↦
      (torusGen (n + 1) θ i.castSucc ^ k i.castSucc : unitary (TorusModel (n + 1) θ))) =
      (List.ofFn fun i : Fin n ↦
        (torusGen n (torusSubMat θ) i ^ k i.castSucc :
          unitary (TorusModel n (torusSubMat θ)))).map
        (Unitary.mapStarAlgHom (torusStepIncl θ)) := by
    rw [List.map_ofFn]; congr 1; funext i
    change torusGen (n + 1) θ i.castSucc ^ k i.castSucc =
      Unitary.mapStarAlgHom (torusStepIncl θ) (torusGen n (torusSubMat θ) i ^ k i.castSucc)
    rw [map_zpow]; exact congrArg (· ^ k i.castSucc) (Subtype.ext (torusGen_castSucc θ i))
  rw [hlist, hmap]
/-- Action of `torusGauge` on an integer power of a generating unitary. -/
lemma torusGauge_zpow_gen {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (j : Fin n) (m : ℤ) :
    torusGauge n θ r ((torusGen n θ j ^ m : unitary (TorusModel n θ)) : TorusModel n θ) =
      torusPhase ((m : ℝ) * r j) •
        ((torusGen n θ j ^ m : unitary (TorusModel n θ)) : TorusModel n θ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Submonoid.coe_mul, map_mul, ih, torusGauge_gen, smul_mul_smul_comm,
      ← torusPhase_add]; congr 2; push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, Submonoid.coe_mul, map_mul, ih]
    have hinv : torusGauge n θ r (((torusGen n θ j)⁻¹ : unitary (TorusModel n θ)) :
        TorusModel n θ) =
        torusPhase (-r j) •
          (((torusGen n θ j)⁻¹ : unitary (TorusModel n θ)) : TorusModel n θ) := by
      change torusGauge n θ r (star (torusGen n θ j : TorusModel n θ)) = _
      rw [map_star, torusGauge_gen, star_smul, ← torusPhase_neg]; rfl
    rw [hinv, smul_mul_smul_comm, ← torusPhase_add]; congr 2; push_cast; ring
/-- Action of `torusGauge` on an ordered monomial `torusMonomial n θ k`. -/
lemma torusGauge_monomial : ∀ {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (k : Fin n → ℤ),
    torusGauge n θ r (torusMonomial n θ k) =
      torusPhase (∑ j : Fin n, (k j : ℝ) * r j) • torusMonomial n θ k
  | 0, θ, r, k => by simp [torusMonomial]
  | n + 1, θ, r, k => by
    rw [torusMonomial_succ, map_mul, Fin.sum_univ_castSucc, torusPhase_add,
      torusGauge_stepIncl, torusGauge_monomial (torusSubMat θ), map_smul,
      torusGauge_zpow_gen θ r (Fin.last n) (k (Fin.last n)), smul_mul_smul_comm]
/-- Commutation relation between integer powers of the crossed-product shift unitary and
elements of the base subalgebra. -/
lemma shift_zpow_mul_incl {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (m : ℤ) (a : A) :
    ((CrossedProductZ.shift π α ^ m : unitary (CrossedProductZ π α)) : CrossedProductZ π α) *
        CrossedProductZ.incl π α a =
      CrossedProductZ.incl π α (autZp α m a) *
        ((CrossedProductZ.shift π α ^ m : unitary (CrossedProductZ π α)) :
          CrossedProductZ π α) :=
  CrossedProductZ.val_injective π α (by
    rw [map_mul, map_mul, CrossedProductZ.val_shift_zpow, CrossedProductZ.val_incl,
      CrossedProductZ.val_incl, bilatShiftPow_mul_regularRep])
/-- Commutation relation between integer powers of the top generator of `TorusModel (n + 1) θ`
and elements of the $n$-torus subalgebra. -/
lemma torusGen_last_zpow_mul_incl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (m : ℤ) (a : TorusModel n (torusSubMat θ)) :
    ((torusGen (n + 1) θ (Fin.last n) ^ m : unitary (TorusModel (n + 1) θ)) :
        TorusModel (n + 1) θ) * torusStepIncl θ a =
      torusStepIncl θ (autZp (torusGauge n (torusSubMat θ) (torusLastRow θ)) m a) *
        ((torusGen (n + 1) θ (Fin.last n) ^ m : unitary (TorusModel (n + 1) θ)) :
          TorusModel (n + 1) θ) := by
  rw [torusGen_last]
  exact shift_zpow_mul_incl (torusRep n (torusSubMat θ))
    (torusGauge n (torusSubMat θ) (torusLastRow θ)) m a
/-- Integer iterates of `torusGauge n θ r` scale the gauge parameter by the integer exponent. -/
lemma autPow_torusGauge {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (m : ℤ)
    (a : TorusModel n θ) :
    autZp (torusGauge n θ r) m a = torusGauge n θ ((m : ℝ) • r) a := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [autPow_apply_succ, ih, ← torusGauge_add]
    refine congrArg (fun s ↦ torusGauge n θ s a) (funext fun j ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  | pred k ih =>
    rw [autPow_apply_pred, ih, torusGauge_symm, ← torusGauge_add]
    refine congrArg (fun s ↦ torusGauge n θ s a) (funext fun j ↦ ?_)
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Finite linear combinations of `torusMonomial n θ k` are dense in `TorusModel n θ`. -/
theorem torusMonomial_dense : ∀ {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (x : TorusModel n θ) {ε : ℝ}, 0 < ε →
    ∃ c : (Fin n → ℤ) →₀ ℂ,
      ‖x - c.sum fun k z ↦ z • torusMonomial n θ k‖ < ε
  | 0, θ, x, ε, hε => by
    let z : ℂ := x
    refine ⟨Finsupp.single 0 z, ?_⟩
    rw [Finsupp.sum_single_index (by simp), torusMonomial_zero]
    have hsm : z • (1 : TorusModel 0 θ) = x := mul_one z
    rw [hsm, sub_self, norm_zero]; exact hε
  | n + 1, θ, x, ε, hε => by
    obtain ⟨y, hy_ball, ⟨p, rfl⟩⟩ := Metric.dense_iff.mp (dense_range_torusStepPoly θ)
      x (ε / 2) (half_pos hε)
    have hxy : ‖x - torusStepPoly θ p‖ < ε / 2 := by
      rw [norm_sub_rev]; simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball
    let N : ℕ := p.support.card + 1
    have hN : (0 : ℝ) < N := by positivity
    have happrox : ∀ m : ℤ, ∃ c : (Fin n → ℤ) →₀ ℂ,
        ‖p m - c.sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k‖ < ε / (2 * N) :=
      fun m ↦ torusMonomial_dense (torusSubMat θ) (p m) (by positivity)
    let cm (m : ℤ) : (Fin n → ℤ) →₀ ℂ := (happrox m).choose
    have hcm (m : ℤ) :
        ‖p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k‖ <
          ε / (2 * N) := (happrox m).choose_spec
    let c : (Fin (n + 1) → ℤ) →₀ ℂ :=
      p.support.sum fun m ↦ (cm m).sum fun k z ↦
        Finsupp.single (Fin.snoc k m)
          (z * torusPhase (∑ i : Fin n, (k i : ℝ) * ((m : ℝ) * torusLastRow θ i)))
    have hcsum : c.sum (fun K z ↦ z • torusMonomial (n + 1) θ K) =
        ∑ m ∈ p.support,
          ((torusGen (n + 1) θ (Fin.last n) ^ m : unitary (TorusModel (n + 1) θ)) :
            TorusModel (n + 1) θ) *
            torusStepIncl θ ((cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k) := by
      have hlin : ∀ f : (Fin (n + 1) → ℤ) →₀ ℂ,
          f.sum (fun K z ↦ z • torusMonomial (n + 1) θ K) =
            (Finsupp.linearCombination ℂ (torusMonomial (n + 1) θ)) f := fun _ ↦ rfl
      rw [hlin]; dsimp only [c]; rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finsupp.sum, map_sum, Finsupp.sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finsupp.linearCombination_single, torusMonomial_succ]
      have hsnoc_cast :
          (fun i : Fin n ↦ (Fin.snoc k m : Fin (n + 1) → ℤ) i.castSucc) = k :=
        funext fun i ↦ by simp only [Fin.snoc_castSucc]
      have hsnoc_last : (Fin.snoc k m : Fin (n + 1) → ℤ) (Fin.last n) = m := by
        simp only [Fin.snoc_last]
      rw [hsnoc_cast, hsnoc_last, map_smul, mul_smul_comm, torusGen_last_zpow_mul_incl,
        autPow_torusGauge, torusGauge_monomial, map_smul, smul_mul_assoc, smul_smul]; congr 1
    have hdiff : ‖torusStepPoly θ p - c.sum (fun K z ↦ z • torusMonomial (n + 1) θ K)‖ ≤
        ∑ m ∈ p.support,
          ‖p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k‖ := by
      rw [torusStepPoly_eq_sum, Finsupp.sum, hcsum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [← mul_sub, ← map_sub]
      let um : TorusModel (n + 1) θ :=
        (torusGen (n + 1) θ (Fin.last n) ^ m : unitary (TorusModel (n + 1) θ))
      have hu1 : ‖um‖ ≤ 1 := by
        have h1 : ‖(1 : TorusModel (n + 1) θ)‖ ≤ 1 := by
          have hs : ‖(1 : TorusModel (n + 1) θ)‖ * ‖(1 : TorusModel (n + 1) θ)‖ =
              ‖(1 : TorusModel (n + 1) θ)‖ := by
            simpa using (CStarRing.norm_star_mul_self (x := (1 : TorusModel (n + 1) θ))).symm
          nlinarith [norm_nonneg (1 : TorusModel (n + 1) θ)]
        have hu : ‖um‖ * ‖um‖ = ‖(1 : TorusModel (n + 1) θ)‖ := by
          rw [← CStarRing.norm_star_mul_self,
            Unitary.star_mul_self_of_mem (torusGen (n + 1) θ (Fin.last n) ^ m).2]
        nlinarith [norm_nonneg um]
      calc ‖um * torusStepIncl θ
              (p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k)‖
          ≤ ‖um‖ * ‖torusStepIncl θ
              (p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k)‖ :=
            norm_mul_le _ _
        _ ≤ 1 * ‖p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k‖ :=
            mul_le_mul hu1 (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hsum_lt : ∑ m ∈ p.support,
        ‖p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k‖ < ε / 2 := by
      calc ∑ m ∈ p.support,
            ‖p m - (cm m).sum fun k z ↦ z • torusMonomial n (torusSubMat θ) k‖
          ≤ ∑ _m ∈ p.support, (ε / (2 * N)) := Finset.sum_le_sum fun m _ ↦ (hcm m).le
        _ = (p.support.card : ℝ) * (ε / (2 * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (N : ℝ) * (ε / (2 * N)) :=
            mul_lt_mul_of_pos_right (by dsimp only [N]; push_cast; linarith) (by positivity)
        _ = ε / 2 := by field_simp
    refine ⟨c, ?_⟩
    let s := c.sum fun K z ↦ z • torusMonomial (n + 1) θ K
    calc ‖x - s‖ = ‖(x - torusStepPoly θ p) + (torusStepPoly θ p - s)‖ := by abel_nf
      _ ≤ ‖x - torusStepPoly θ p‖ + ‖torusStepPoly θ p - s‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxy (hdiff.trans_lt hsum_lt)
      _ = ε := add_halves ε

end TorusModelSection

/-! ### Section 2: Canonical Torus Trace and Finite Cyclic Gauge-Averaging Uniqueness on $K_0$ -/

section TorusTraceSection

/-- Vacuum vector $\Omega_n \in \mathrm{TorusHilbert}\,n$ supported at $0 \in \mathbb{Z}^n$. -/
noncomputable def torusVacuum : ∀ n : ℕ, TorusHilbert n
  | 0 => (1 : ℂ)
  | n + 1 => coordInclZ (TorusHilbert n) 0 (torusVacuum n)

/-- The vacuum vector `torusVacuum n` has unit norm. -/
@[simp] lemma norm_torusVacuum : ∀ n : ℕ, ‖torusVacuum n‖ = 1
  | 0 => by change ‖(1 : ℂ)‖ = 1; exact norm_one
  | n + 1 => by
    change ‖coordInclZ (TorusHilbert n) 0 (torusVacuum n)‖ = 1
    rw [norm_coordInclZ_apply, norm_torusVacuum n]

/-- Canonical vector-state trace $\tau_0(x) = \langle \Omega_n, \pi_n(x)\Omega_n \rangle$ on
`TorusModel n θ`. -/
noncomputable def torusTrace (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    TorusModel n θ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪torusVacuum n, torusRep n θ x (torusVacuum n)⟫_ℂ
      map_add' := fun x y ↦ by rw [map_add, FunLike.coe_add, Pi.add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]; rfl }
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      change 0 ≤ ⟪torusVacuum n, torusRep n θ (star y * y) (torusVacuum n)⟫_ℂ
      rw [map_mul, map_star, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

/-- Evaluation formula for `torusTrace n θ` as a vacuum vector state. -/
lemma torusTrace_apply (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (x : TorusModel n θ) :
    torusTrace n θ x = ⟪torusVacuum n, torusRep n θ x (torusVacuum n)⟫_ℂ := rfl

/-- Normalization of `torusTrace n θ`: $\tau_0(1) = 1$. -/
lemma torusTrace_one (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    torusTrace n θ 1 = 1 := by
  rw [torusTrace_apply, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, norm_torusVacuum]; simp

/-- Contractivity of `torusTrace n θ`: $\|\tau_0(x)\| \le \|x\|$. -/
lemma norm_torusTrace_le (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (x : TorusModel n θ) :
    ‖torusTrace n θ x‖ ≤ ‖x‖ := by
  rw [torusTrace_apply]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (torusVacuum n) (torusRep n θ x (torusVacuum n))
  have h2 := ContinuousLinearMap.le_opNorm (torusRep n θ x) (torusVacuum n)
  rw [norm_torusVacuum, one_mul] at h1; rw [norm_torusVacuum, mul_one] at h2
  exact (h1.trans h2).trans (NonUnitalStarAlgHom.norm_apply_le _ _)

/-- Continuity of the canonical trace `torusTrace n θ`. -/
lemma continuous_torusTrace (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (torusTrace n θ) := by
  rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (norm_torusTrace_le n θ (y - x)).trans_lt (by simpa [dist_eq_norm] using hy)

/-- Evaluation of `torusTrace (n + 1) θ` on $u_n^k \cdot \iota(a)$ selects the $k = 0$ mode. -/
lemma torusTrace_succ_shift_zpow_mul_incl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : ℤ) (a : TorusModel n (torusSubMat θ)) :
    torusTrace (n + 1) θ
        (((torusGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusModel (n + 1) θ)) :
          TorusModel (n + 1) θ) * torusStepIncl θ a) =
      if k = 0 then torusTrace n (torusSubMat θ) a else 0 := by
  let π := torusRep n (torusSubMat θ)
  let α := torusGauge n (torusSubMat θ) (torusLastRow θ)
  rw [torusTrace_apply, torusGen_last]
  change ⟪coordInclZ (TorusHilbert n) 0 (torusVacuum n),
      (CrossedProductZ.val π α
        (((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) :
          CrossedProductZ π α) * CrossedProductZ.incl π α a))
      (coordInclZ (TorusHilbert n) 0 (torusVacuum n))⟫_ℂ = _
  rw [map_mul, CrossedProductZ.val_shift_zpow, CrossedProductZ.val_incl,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_coordInclZ, coordEvalZ_apply, bilatShiftPow_apply, regularRep_apply,
    coordInclZ_apply, lp.single_apply]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, sub_zero, torusTrace_apply]; rfl
  · simp [hk]

/-- `torusTrace (n + 1) θ` on a step trigonometric polynomial evaluates `torusTrace n` on the
constant coefficient $c(0)$. -/
lemma torusTrace_succ_poly {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℤ →₀ TorusModel n (torusSubMat θ)) :
    torusTrace (n + 1) θ (torusStepPoly θ c) = torusTrace n (torusSubMat θ) (c 0) := by
  rw [torusStepPoly_eq_sum, Finsupp.sum, map_sum]
  have hterm : ∀ k ∈ c.support,
      torusTrace (n + 1) θ
        (((torusGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusModel (n + 1) θ)) :
          TorusModel (n + 1) θ) * torusStepIncl θ (c k)) =
        if k = 0 then torusTrace n (torusSubMat θ) (c 0) else 0 := fun k _ ↦ by
    rw [torusTrace_succ_shift_zpow_mul_incl]; split_ifs with h <;> [subst h; skip] <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h0
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h0, map_zero]

/-- Gauge invariance of `torusTrace n θ`. -/
theorem torusTrace_gauge : ∀ (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (x : TorusModel n θ),
    torusTrace n θ (torusGauge n θ r x) = torusTrace n θ x
  | 0, _, _, _ => rfl
  | n + 1, θ, r, x => by
    have hclosed : IsClosed {y : TorusModel (n + 1) θ |
        torusTrace (n + 1) θ (torusGauge (n + 1) θ r y) = torusTrace (n + 1) θ y} :=
      isClosed_eq
        ((continuous_torusTrace (n + 1) θ).comp
          (continuous_starAlgHom (torusGauge (n + 1) θ r).toStarAlgHom))
        (continuous_torusTrace (n + 1) θ)
    suffices hpoly : ∀ c : ℤ →₀ TorusModel n (torusSubMat θ),
        torusTrace (n + 1) θ (torusGauge (n + 1) θ r (torusStepPoly θ c)) =
          torusTrace (n + 1) θ (torusStepPoly θ c) by
      have hsub : Set.range (torusStepPoly θ) ⊆
          {y | torusTrace (n + 1) θ (torusGauge (n + 1) θ r y) = torusTrace (n + 1) θ y} := by
        rintro _ ⟨c, rfl⟩; exact hpoly c
      exact closure_minimal hsub hclosed
        ((dense_range_torusStepPoly θ).closure_eq.symm ▸ Set.mem_univ x)
    intro c
    rw [torusTrace_succ_poly, torusStepPoly_eq_sum, Finsupp.sum, map_sum, map_sum]
    have hterm : ∀ k ∈ c.support,
        torusTrace (n + 1) θ
          (torusGauge (n + 1) θ r
            (((torusGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusModel (n + 1) θ)) :
              TorusModel (n + 1) θ) * torusStepIncl θ (c k))) =
          if k = 0 then torusTrace n (torusSubMat θ) (c 0) else 0 := fun k _ ↦ by
      rw [map_mul, torusGauge_zpow_gen θ r (Fin.last n) k, torusGauge_stepIncl,
        smul_mul_assoc, map_smul, torusTrace_succ_shift_zpow_mul_incl]
      split_ifs with hk
      · subst hk; simp [torusTrace_gauge n (torusSubMat θ)]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with h0
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h0, map_zero]

/-- `torusTrace n θ` is a tracial state on `TorusModel n θ`. -/
theorem torusTrace_isTracialState : ∀ (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ),
    (torusTrace n θ).IsTracialState
  | 0, θ => ⟨torusTrace_one 0 θ, fun x y ↦ by
      let a : ℂ := x; let b : ℂ := y
      exact congrArg (torusTrace 0 θ) (mul_comm a b)⟩
  | n + 1, θ => by
    refine ⟨torusTrace_one (n + 1) θ, fun x y ↦ ?_⟩
    let α := torusGauge n (torusSubMat θ) (torusLastRow θ)
    have hIH := torusTrace_isTracialState n (torusSubMat θ)
    have hmono : ∀ (j k : ℤ) (a b : TorusModel n (torusSubMat θ)),
        torusTrace (n + 1) θ
          ((((torusGen (n + 1) θ (Fin.last n) ^ j : unitary _) : TorusModel (n + 1) θ) *
              torusStepIncl θ a) *
            (((torusGen (n + 1) θ (Fin.last n) ^ k : unitary _) : TorusModel (n + 1) θ) *
              torusStepIncl θ b)) =
        torusTrace (n + 1) θ
          ((((torusGen (n + 1) θ (Fin.last n) ^ k : unitary _) : TorusModel (n + 1) θ) *
              torusStepIncl θ b) *
            (((torusGen (n + 1) θ (Fin.last n) ^ j : unitary _) : TorusModel (n + 1) θ) *
              torusStepIncl θ a)) := by
      intro j k a b
      have hmul : ∀ (p q : ℤ) (u v : TorusModel n (torusSubMat θ)),
          (((torusGen (n + 1) θ (Fin.last n) ^ p : unitary _) : TorusModel (n + 1) θ) *
              torusStepIncl θ u) *
            (((torusGen (n + 1) θ (Fin.last n) ^ q : unitary _) : TorusModel (n + 1) θ) *
              torusStepIncl θ v) =
          ((torusGen (n + 1) θ (Fin.last n) ^ (p + q) : unitary _) : TorusModel (n + 1) θ) *
            torusStepIncl θ (autZp α (-q) u * v) := fun p q u v ↦ by
        calc (((torusGen (n + 1) θ (Fin.last n) ^ p : unitary _) : TorusModel (n + 1) θ) *
                torusStepIncl θ u) *
              (((torusGen (n + 1) θ (Fin.last n) ^ q : unitary _) : TorusModel (n + 1) θ) *
                torusStepIncl θ v)
            = ((torusGen (n + 1) θ (Fin.last n) ^ p : unitary _) : TorusModel (n + 1) θ) *
                (torusStepIncl θ u *
                  ((torusGen (n + 1) θ (Fin.last n) ^ q : unitary _) : TorusModel (n + 1) θ)) *
                torusStepIncl θ v := by noncomm_ring
          _ = ((torusGen (n + 1) θ (Fin.last n) ^ p : unitary _) : TorusModel (n + 1) θ) *
                (((torusGen (n + 1) θ (Fin.last n) ^ q : unitary _) : TorusModel (n + 1) θ) *
                  torusStepIncl θ (autZp α (-q) u)) * torusStepIncl θ v := by
              congr 2
              have h := torusGen_last_zpow_mul_incl θ q (autZp α (-q) u)
              rw [autZp_apply_neg] at h; exact h.symm
          _ = (((torusGen (n + 1) θ (Fin.last n) ^ p : unitary _) : TorusModel (n + 1) θ) *
                ((torusGen (n + 1) θ (Fin.last n) ^ q : unitary _) : TorusModel (n + 1) θ)) *
                (torusStepIncl θ (autZp α (-q) u) * torusStepIncl θ v) := by noncomm_ring
          _ = ((torusGen (n + 1) θ (Fin.last n) ^ (p + q) : unitary _) : TorusModel (n + 1) θ) *
                torusStepIncl θ (autZp α (-q) u * v) := by
              rw [← Submonoid.coe_mul, ← zpow_add, map_mul]
      rw [hmul j k a b, hmul k j b a, torusTrace_succ_shift_zpow_mul_incl,
        torusTrace_succ_shift_zpow_mul_incl, add_comm k j]
      split_ifs with hjk
      · have hk : k = -j := by omega
        subst hk; simp only [neg_neg]
        rw [autPow_torusGauge, autPow_torusGauge, hIH.map_mul_comm]
        calc torusTrace n (torusSubMat θ) (b * torusGauge n (torusSubMat θ) ((j : ℝ) • _) a)
            = torusTrace n (torusSubMat θ)
                (torusGauge n (torusSubMat θ) ((-(j : ℝ)) • _)
                  (b * torusGauge n (torusSubMat θ) ((j : ℝ) • _) a)) :=
              (torusTrace_gauge n (torusSubMat θ) _ _).symm
          _ = torusTrace n (torusSubMat θ)
                (torusGauge n (torusSubMat θ) (((-j : ℤ) : ℝ) • _) b * a) := by
              rw [map_mul, ← torusGauge_add]
              have h0 : (-(j : ℝ)) • torusLastRow θ + (j : ℝ) • torusLastRow θ = 0 := by
                rw [← add_smul, neg_add_cancel, zero_smul]
              rw [h0, torusGauge_zero]; simp
      · rfl
    have hpoly2 : ∀ c₁ c₂ : ℤ →₀ TorusModel n (torusSubMat θ),
        torusTrace (n + 1) θ (torusStepPoly θ c₁ * torusStepPoly θ c₂) =
          torusTrace (n + 1) θ (torusStepPoly θ c₂ * torusStepPoly θ c₁) := by
      intro c₁ c₂
      rw [torusStepPoly_eq_sum, torusStepPoly_eq_sum, Finsupp.sum, Finsupp.sum,
        Finset.sum_mul, map_sum, Finset.sum_mul, map_sum]
      simp_rw [Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ hmono k j (c₁ k) (c₂ j)
    have hfixed : ∀ c₁ : ℤ →₀ TorusModel n (torusSubMat θ),
        torusTrace (n + 1) θ (torusStepPoly θ c₁ * y) =
          torusTrace (n + 1) θ (y * torusStepPoly θ c₁) := fun c₁ ↦ by
      have hcl : IsClosed {z : TorusModel (n + 1) θ |
          torusTrace (n + 1) θ (torusStepPoly θ c₁ * z) =
            torusTrace (n + 1) θ (z * torusStepPoly θ c₁)} :=
        isClosed_eq
          ((continuous_torusTrace (n + 1) θ).comp (continuous_const.mul continuous_id))
          ((continuous_torusTrace (n + 1) θ).comp (continuous_id.mul continuous_const))
      exact closure_minimal (by rintro _ ⟨c₂, rfl⟩; exact hpoly2 c₁ c₂) hcl
        ((dense_range_torusStepPoly θ).closure_eq.symm ▸ Set.mem_univ y)
    have hcl2 : IsClosed {z : TorusModel (n + 1) θ |
        torusTrace (n + 1) θ (z * y) = torusTrace (n + 1) θ (y * z)} :=
      isClosed_eq
        ((continuous_torusTrace (n + 1) θ).comp (continuous_id.mul continuous_const))
        ((continuous_torusTrace (n + 1) θ).comp (continuous_const.mul continuous_id))
    exact closure_minimal (by rintro _ ⟨c₁, rfl⟩; exact hfixed c₁) hcl2
      ((dense_range_torusStepPoly θ).closure_eq.symm ▸ Set.mem_univ x)

/-- `torusTrace n θ` vanishes on every nontrivial ordered monomial. -/
theorem torusTrace_monomial_eq_zero : ∀ {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin n → ℤ}, k ≠ 0 → torusTrace n θ (torusMonomial n θ k) = 0
  | 0, _, k, hk => absurd (Subsingleton.elim k 0) hk
  | n + 1, θ, k, hk => by
    rw [torusMonomial_succ, (torusTrace_isTracialState (n + 1) θ).map_mul_comm,
      torusTrace_succ_shift_zpow_mul_incl]
    by_cases hlast : k (Fin.last n) = 0
    · simp only [hlast, ↓reduceIte]
      have hsub : (fun i : Fin n ↦ k i.castSucc) ≠ 0 := fun h0 ↦ hk (funext fun j ↦
        Fin.lastCases hlast (fun i ↦ congrFun h0 i) j)
      exact torusTrace_monomial_eq_zero (torusSubMat θ) hsub
    · simp [hlast]

/-- Every gauge automorphism is homotopic to `id`, hence acts trivially on $K_0$. -/
theorem torusGauge_k0_eq_id (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    StarProjection.OrderedK0.map (torusGauge n θ r).toStarAlgHom =
      AddMonoidHom.id (StarProjection.OrderedK0 (TorusModel n θ)) := by
  let H : unitInterval → (TorusModel n θ →⋆ₐ[ℂ] TorusModel n θ) :=
    fun t ↦ (torusGauge n θ ((t : ℝ) • r)).toStarAlgHom
  have hcont : ∀ x, Continuous fun t : unitInterval ↦ H t x :=
    fun x ↦ (torusGauge_continuous n θ x).comp (continuous_subtype_val.smul continuous_const)
  have hhom := StarProjection.OrderedK0.map_eq_of_homotopy hcont
  have h0 : H 0 = StarAlgHom.id ℂ _ := StarAlgHom.ext fun x ↦ by
    change torusGauge n θ ((0 : ℝ) • r) x = x; rw [zero_smul, torusGauge_zero]
  have h1 : H 1 = (torusGauge n θ r).toStarAlgHom := StarAlgHom.ext fun x ↦ by
    change torusGauge n θ ((1 : ℝ) • r) x = torusGauge n θ r x; rw [one_smul]
  rw [h0, h1] at hhom; rw [← hhom]
  exact (StarProjection.OrderedK0.map_congr (ψ := NonUnitalStarRingHom.id _) fun _ ↦ rfl).trans
    StarProjection.OrderedK0.map_id

/-- Every gauge automorphism is homotopic to `id`, hence acts trivially on $K_1$. -/
theorem torusGauge_k1_eq_id (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    K1Group.map (torusGauge n θ r).toStarAlgHom = AddMonoidHom.id (K1Group (TorusModel n θ)) := by
  let H : unitInterval → (TorusModel n θ →⋆ₐ[ℂ] TorusModel n θ) :=
    fun t ↦ (torusGauge n θ ((t : ℝ) • r)).toStarAlgHom
  have hcont : ∀ x, Continuous fun t : unitInterval ↦ H t x :=
    fun x ↦ (torusGauge_continuous n θ x).comp (continuous_subtype_val.smul continuous_const)
  have hhom := K1Group.map_eq_of_homotopy hcont
  have h0 : H 0 = StarAlgHom.id ℂ _ := StarAlgHom.ext fun x ↦ by
    change torusGauge n θ ((0 : ℝ) • r) x = x; rw [zero_smul, torusGauge_zero]
  have h1 : H 1 = (torusGauge n θ r).toStarAlgHom := StarAlgHom.ext fun x ↦ by
    change torusGauge n θ ((1 : ℝ) • r) x = torusGauge n θ r x; rw [one_smul]
  rw [h0, h1] at hhom; rw [← hhom, K1Group.map_id]

private lemma norm_apply_le_of_isTracialState {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    ‖τ a‖ ≤ ‖a‖ := by
  let ω := PositiveContinuousLinearMap.ofClass τ
  have h1 : (‖(ω : A →L[ℂ] ℂ)‖ : ℂ) = 1 :=
    (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ω).trans hτ.map_one
  have hnorm : ‖(ω : A →L[ℂ] ℂ)‖ = 1 := Complex.ofReal_injective (by simpa using h1)
  have hle := (ω : A →L[ℂ] ℂ).le_opNorm a
  rw [hnorm, one_mul] at hle
  exact hle

private lemma sum_torusPhase_div_eq_zero {M : ℕ} {k : ℤ} (hk : k ≠ 0) (hM : k.natAbs < M) :
    ∑ r : Fin M, torusPhase ((k : ℝ) * ((r : ℕ) : ℝ) / M) = 0 := by
  let ω : ℂ := torusPhase ((k : ℝ) / M)
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
    exact_mod_cast this
  have hne : ω ≠ 1 := by
    intro h1
    dsimp only [ω, torusPhase] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : (((k : ℝ) / M : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc 2 * Real.pi * Complex.I * (((k : ℝ) / M : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = 2 * Real.pi * Complex.I * (m : ℂ) := mul_comm _ _
    have hreal : (k : ℝ) / M = m := by
      exact_mod_cast hrat
    have hint : k = m * (M : ℤ) := by
      have hr : (k : ℝ) = (m : ℝ) * (M : ℝ) := (div_eq_iff hMpos.ne').mp hreal
      exact_mod_cast hr
    have hdvd : M ∣ k.natAbs := by
      rw [hint, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left M m.natAbs
    have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hM)
  have hpow : ω ^ M = 1 := by
    have hz : ω ^ M = ω ^ (M : ℤ) := (zpow_natCast ω M).symm
    rw [hz, torusPhase_zpow]
    have hmul : ((M : ℤ) : ℝ) * ((k : ℝ) / M) = (k : ℝ) := by
      push_cast; field_simp
    rw [hmul, torusPhase_int]
  have hsum : ∑ r : Fin M, torusPhase ((k : ℝ) * ((r : ℕ) : ℝ) / M) =
      ∑ r ∈ Finset.range M, ω ^ r := by
    rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ω ^ r) M]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hz : ω ^ (r : ℕ) = ω ^ ((r : ℕ) : ℤ) := (zpow_natCast ω r).symm
    rw [hz, torusPhase_zpow]
    congr 1; push_cast; ring
  rw [hsum]
  have hgeom := geom_sum_mul ω M
  rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- **Finite Cyclic Gauge-Averaging Theorem**: EVERY tracial state $\tau$ on `TorusModel n θ`
induces the exact same $K_0$-trace homomorphism as the canonical trace `torusTrace n θ`! -/
theorem k0TraceHom_eq_torusTrace {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {τ : TorusModel n θ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    hτ.k0TraceHom = (torusTrace_isTracialState n θ).k0TraceHom := by
  let c (M : ℕ) : ℝ := (((M + 1 : ℕ) : ℝ) ^ n)⁻¹
  have hc_pos : ∀ M : ℕ, 0 < c M := fun M ↦ by dsimp only [c]; positivity
  let avg (M : ℕ) : TorusModel n θ →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun x ↦ (c M : ℂ) *
          ∑ r : Fin n → Fin (M + 1),
            τ (torusGauge n θ (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ)) x)
        map_add' := fun x y ↦ by
          simp only [map_add, Finset.sum_add_distrib, mul_add]
        map_smul' := fun s x ↦ by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
      fun x hx ↦ mul_nonneg
        (Complex.nonneg_iff.mpr ⟨by simpa using (hc_pos M).le, by simp⟩)
        (Finset.sum_nonneg fun r _ ↦ by
          obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
          rw [map_mul, map_star]
          exact τ.map_nonneg (star_mul_self_nonneg _))
  have havg_tr : ∀ M : ℕ, (avg M).IsTracialState := fun M ↦ by
    refine ⟨?_, fun x y ↦ ?_⟩
    · change (c M : ℂ) *
          ∑ _r : Fin n → Fin (M + 1), τ (torusGauge n θ _ 1) = 1
      simp only [map_one, hτ.map_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hne : (((M + 1 : ℕ) : ℝ) ^ n) ≠ 0 :=
        (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos M)) n).ne'
      dsimp only [c]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Nat.cast_pow, inv_mul_cancel₀ hne,
        Complex.ofReal_one]
    · change (c M : ℂ) * ∑ r : Fin n → Fin (M + 1), τ (torusGauge n θ _ (x * y)) =
        (c M : ℂ) * ∑ r : Fin n → Fin (M + 1), τ (torusGauge n θ _ (y * x))
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul (torusGauge n θ _), map_mul (torusGauge n θ _), hτ.map_mul_comm]
  have havg_k0 : ∀ (M : ℕ) (P : StarProjection.MatrixProjection (TorusModel n θ)),
      (havg_tr M).k0TraceHom (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P)) =
        hτ.k0TraceHom (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P)) := by
    intro M P
    have hgauge_eq : ∀ s : Fin n → ℝ,
        (∑ i, τ (torusGauge n θ s (P.proj i i))).re =
          (∑ i, τ (P.proj i i)).re := fun s ↦ by
      have hcongr : StarProjection.OrderedK0.map (torusGauge n θ s).toStarAlgHom
          (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P)) =
          StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P) := by
        rw [torusGauge_k0_eq_id]; rfl
      have h1 := congrArg hτ.k0TraceHom hcongr
      rw [StarProjection.OrderedK0.map_toOrderedK0, StarProjection.ProjectionMonoid.map_mk,
        PositiveLinearMap.IsTracialState.k0TraceHom_toOrderedK0,
        PositiveLinearMap.IsTracialState.k0TraceHom_toOrderedK0,
        PositiveLinearMap.IsTracialState.projectionMonoidTraceHom_mk,
        PositiveLinearMap.IsTracialState.projectionMonoidTraceHom_mk,
        PositiveLinearMap.matrixTraceSum_def, PositiveLinearMap.matrixTraceSum_def] at h1
      exact h1
    simp only [PositiveLinearMap.IsTracialState.k0TraceHom_toOrderedK0,
      PositiveLinearMap.IsTracialState.projectionMonoidTraceHom_mk,
      PositiveLinearMap.matrixTraceSum_def]
    change (∑ i : Fin P.size, (c M : ℂ) *
        ∑ r : Fin n → Fin (M + 1),
          τ (torusGauge n θ (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ)) (P.proj i i))).re = _
    rw [← Finset.mul_sum, Finset.sum_comm, Complex.re_ofReal_mul, Complex.re_sum]
    have hterm : ∀ r : Fin n → Fin (M + 1),
        (∑ i, τ (torusGauge n θ (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ))
          (P.proj i i))).re = (∑ i, τ (P.proj i i)).re := fun r ↦
      hgauge_eq (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ))
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hne : (((M + 1 : ℕ) : ℝ) ^ n) ≠ 0 :=
      (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos M)) n).ne'
    dsimp only [c]; rw [← mul_assoc, Nat.cast_pow, inv_mul_cancel₀ hne, one_mul]
  have hmono_lim : ∀ (k : Fin n → ℤ) (M : ℕ),
      (∀ j : Fin n, (k j).natAbs < M + 1) →
      avg M (torusMonomial n θ k) = torusTrace n θ (torusMonomial n θ k) := by
    intro k M hM
    by_cases hk : k = 0
    · subst hk; rw [torusMonomial_zero, (havg_tr M).map_one, torusTrace_one]
    · rw [torusTrace_monomial_eq_zero θ hk]
      have hex : ∃ j₀ : Fin n, k j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      change (c M : ℂ) * ∑ r : Fin n → Fin (M + 1),
          τ (torusGauge n θ (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ))
            (torusMonomial n θ k)) = 0
      have hsum0 : ∑ r : Fin n → Fin (M + 1),
          τ (torusGauge n θ (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ))
            (torusMonomial n θ k)) = 0 := by
        have hfact : ∀ r : Fin n → Fin (M + 1),
            τ (torusGauge n θ (fun j ↦ ((r j : ℕ) : ℝ) / (M + 1 : ℕ))
              (torusMonomial n θ k)) =
            (∏ j : Fin n, torusPhase ((k j : ℝ) * ((r j : ℕ) : ℝ) / (M + 1 : ℕ))) *
              τ (torusMonomial n θ k) := fun r ↦ by
          rw [torusGauge_monomial, map_smul, smul_eq_mul]
          congr 1
          rw [torusPhase, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [torusPhase]; congr 1; push_cast; ring
        simp_rw [hfact, ← Finset.sum_mul]
        have hprod : ∑ r : Fin n → Fin (M + 1),
            ∏ j : Fin n, torusPhase ((k j : ℝ) * ((r j : ℕ) : ℝ) / (M + 1 : ℕ)) =
            ∏ j : Fin n, ∑ s : Fin (M + 1),
              torusPhase ((k j : ℝ) * ((s : ℕ) : ℝ) / (M + 1 : ℕ)) :=
          (Fintype.prod_sum fun j (s : Fin (M + 1)) ↦
            torusPhase ((k j : ℝ) * ((s : ℕ) : ℝ) / (M + 1 : ℕ))).symm
        rw [hprod, Finset.prod_eq_zero (Finset.mem_univ j₀)
          (sum_torusPhase_div_eq_zero hj₀ (hM j₀)), zero_mul]
      rw [hsum0, mul_zero]
  have htendsto : ∀ x : TorusModel n θ,
      Filter.Tendsto (fun M : ℕ ↦ avg M x) Filter.atTop (nhds (torusTrace n θ x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨c, hc⟩ := torusMonomial_dense θ x (half_pos hε)
    let B : ℕ := c.support.sup fun k ↦ Finset.univ.sup fun j : Fin n ↦ (k j).natAbs
    refine ⟨B, fun M hM ↦ ?_⟩
    let p : TorusModel n θ := c.sum fun k z ↦ z • torusMonomial n θ k
    have hp_eq : avg M p = torusTrace n θ p := by
      dsimp only [p]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      refine hmono_lim k M fun j ↦ ?_
      have hle1 : (k j).natAbs ≤ Finset.univ.sup fun i : Fin n ↦ (k i).natAbs :=
        Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ j)
      have hle2 : (Finset.univ.sup fun i : Fin n ↦ (k i).natAbs) ≤ B :=
        Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i : Fin n ↦ (k i).natAbs) hk
      omega
    rw [dist_eq_norm]
    have hsplit : avg M x - torusTrace n θ x = avg M (x - p) - torusTrace n θ (x - p) := by
      rw [map_sub, map_sub, hp_eq]; ring
    rw [hsplit]
    calc ‖avg M (x - p) - torusTrace n θ (x - p)‖
        ≤ ‖avg M (x - p)‖ + ‖torusTrace n θ (x - p)‖ := norm_sub_le _ _
      _ ≤ ‖x - p‖ + ‖x - p‖ :=
          add_le_add (norm_apply_le_of_isTracialState (havg_tr M) (x - p))
            (norm_torusTrace_le n θ (x - p))
      _ < ε / 2 + ε / 2 := add_lt_add hc hc
      _ = ε := add_halves ε
  refine StarProjection.OrderedK0.hom_ext fun x ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) x
  have hsum_tendsto : ∀ s : Finset (Fin P.size),
      Filter.Tendsto (fun M : ℕ ↦ ∑ i ∈ s, avg M (P.proj i i))
        Filter.atTop (nhds (∑ i ∈ s, torusTrace n θ (P.proj i i))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (htendsto (P.proj a a)).add ih
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ (havg_tr M).k0TraceHom
        (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P))) Filter.atTop
      (nhds ((torusTrace_isTracialState n θ).k0TraceHom
        (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P)))) := by
    simp only [PositiveLinearMap.IsTracialState.k0TraceHom_toOrderedK0,
      PositiveLinearMap.IsTracialState.projectionMonoidTraceHom_mk,
      PositiveLinearMap.matrixTraceSum_def]
    exact Complex.continuous_re.continuousAt.tendsto.comp (hsum_tendsto Finset.univ)
  have hconst : Filter.Tendsto
      (fun M : ℕ ↦ (havg_tr M).k0TraceHom
        (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P))) Filter.atTop
      (nhds (hτ.k0TraceHom
        (StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P)))) := by
    simp_rw [havg_k0]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst hlim

end TorusTraceSection

/-! ### Section 3: Elliott Part 1 ($K_0$ and $K_1$ Rank) and `ULift` Transfer -/

section ElliottRankSection

private lemma finsetSuccErase_map {n : ℕ} (s : Finset (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ s).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩ =
      s.erase (Fin.last n) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.castSucc_ne_last i, hi⟩
  · rintro ⟨hxl, hxs⟩
    refine ⟨x.castPred hxl, ?_, Fin.castSucc_castPred x hxl⟩
    rwa [Fin.castSucc_castPred x hxl]

private def finsetSuccParitySum (n : ℕ) (P Q : ℕ → Prop)
    (hPQ : ∀ k, P (k + 1) → Q k) (hQP : ∀ k, Q k → P (k + 1)) :
    {s : Finset (Fin (n + 1)) // P s.card} ≃
      {s : Finset (Fin n) // P s.card} ⊕ {s : Finset (Fin n) // Q s.card} where
  toFun := fun ⟨s, hs⟩ ↦
    let t : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ s
    have ht_card : t.card = (s.erase (Fin.last n)).card := by
      rw [← finsetSuccErase_map s, Finset.card_map]
    if h : Fin.last n ∈ s then
      Sum.inr ⟨t, hPQ t.card ((ht_card ▸ Finset.card_erase_add_one h).symm ▸ hs)⟩
    else
      Sum.inl ⟨t, by rwa [ht_card, Finset.erase_eq_of_notMem h]⟩
  invFun := fun x ↦ match x with
    | Sum.inl ⟨t, ht⟩ =>
      ⟨t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, by simpa using ht⟩
    | Sum.inr ⟨t, ht⟩ =>
      ⟨insert (Fin.last n) (t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩), by
        rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
        exact hQP t.card ht⟩
  left_inv := fun ⟨s, _⟩ ↦ by
    dsimp only
    split_ifs with h
    · exact Subtype.ext (by dsimp only; rw [finsetSuccErase_map s, Finset.insert_erase h])
    · exact Subtype.ext (by dsimp only; rw [finsetSuccErase_map s, Finset.erase_eq_of_notMem h])
  right_inv := fun x ↦ by
    cases x with
    | inl p =>
      rcases p with ⟨t, _⟩
      have hnot : Fin.last n ∉ t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        simp [Fin.castSucc_ne_last]
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Subtype.ext; ext i; simp
    | inr p =>
      rcases p with ⟨t, _⟩
      have hmem : Fin.last n ∈ insert (Fin.last n)
          (t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := Finset.mem_insert_self _ _
      simp only [hmem, ↓reduceDIte]
      congr 1; apply Subtype.ext; ext i; simp [Fin.castSucc_ne_last]

private def evenFinsetSuccSum (n : ℕ) :
    {s : Finset (Fin (n + 1)) // Even s.card} ≃
      {s : Finset (Fin n) // Even s.card} ⊕ {s : Finset (Fin n) // Odd s.card} :=
  finsetSuccParitySum n Even Odd
    (fun _ h ↦ Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)) (fun _ h ↦ h.add_one)

private def oddFinsetSuccSum (n : ℕ) :
    {s : Finset (Fin (n + 1)) // Odd s.card} ≃
      {s : Finset (Fin n) // Odd s.card} ⊕ {s : Finset (Fin n) // Even s.card} :=
  finsetSuccParitySum n Odd Even
    (fun _ h ↦ Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)) (fun _ h ↦ h.add_one)

private def piIntSumEquiv {I J : Type*} : ((I → ℤ) × (J → ℤ)) ≃+ (I ⊕ J → ℤ) where
  toFun p x := Sum.elim p.1 p.2 x
  invFun f := (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
  left_inv _ := rfl
  right_inv f := funext fun x ↦ by cases x <;> rfl
  map_add' _ _ := funext fun x ↦ by cases x <;> rfl

private def piIntCongr {I J : Type*} (e : I ≃ J) : (I → ℤ) ≃+ (J → ℤ) where
  toFun f j := f (e.symm j)
  invFun g i := g (e i)
  left_inv f := funext fun i ↦ congrArg f (e.symm_apply_apply i)
  right_inv g := funext fun j ↦ congrArg g (e.apply_symm_apply j)
  map_add' _ _ := rfl

/-- **Elliott's $K_0$- and $K_1$-rank theorem for `TorusModel n θ`**:
$K_0(A_\theta) \simeq_+ \mathbb{Z}^{\{S \subseteq \mathrm{Fin}\,n : |S|\text{ even}\}}$ and
$K_1(A_\theta) \simeq_+ \mathbb{Z}^{\{S \subseteq \mathrm{Fin}\,n : |S|\text{ odd}\}}$. -/
theorem torusModel_k0_k1_equiv : ∀ (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ),
    Nonempty (StarProjection.OrderedK0 (TorusModel n θ) ≃+
        ({s : Finset (Fin n) // Even s.card} → ℤ)) ∧
      Nonempty (K1Group (TorusModel n θ) ≃+ ({s : Finset (Fin n) // Odd s.card} → ℤ))
  | 0, _ => by
    constructor
    · let eC : StarProjection.OrderedK0 ℂ ≃+ ℤ :=
        StarProjection.orderedK0EquivIntOfEquivNat StarProjection.projectionMonoidComplexEquivNat
      exact ⟨eC.trans
        { toFun := fun z _ ↦ z
          invFun := fun f ↦ f ⟨∅, ⟨0, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ funext fun ⟨s, _⟩ ↦
            congrArg f (Subtype.ext (Subsingleton.elim (∅ : Finset (Fin 0)) s))
          map_add' := fun _ _ ↦ rfl }⟩
    · let hsub₁ : Subsingleton ({s : Finset (Fin 0) // Odd s.card} → ℤ) :=
        ⟨fun f g ↦ funext fun ⟨s, hs⟩ ↦ by
          have hs0 : s = ∅ := Subsingleton.elim s ∅; subst hs0; simp at hs⟩
      let hsub₀ : Subsingleton (K1Group ℂ) := K1Group.subsingleton_complex
      exact ⟨{
        toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ @Subsingleton.elim _ hsub₀ _ x
        right_inv := fun y ↦ @Subsingleton.elim _ hsub₁ _ y
        map_add' := fun _ _ ↦ by simp }⟩
  | n + 1, θ => by
    obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := torusModel_k0_k1_equiv n (torusSubMat θ)
    have hα0 : StarProjection.OrderedK0.map
        (torusGauge n (torusSubMat θ) (torusLastRow θ)).symm.toStarAlgHom =
          AddMonoidHom.id _ := by
      rw [torusGauge_symm]; exact torusGauge_k0_eq_id n (torusSubMat θ) _
    have hα1 : K1Group.map
        (torusGauge n (torusSubMat θ) (torusLastRow θ)).symm.toStarAlgHom =
          AddMonoidHom.id _ := by
      rw [torusGauge_symm]; exact torusGauge_k1_eq_id n (torusSubMat θ) _
    obtain ⟨⟨E₀⟩, ⟨E₁⟩⟩ := CrossedProductZ.k0_k1_equiv_prod_of_id_action
      (torusRep_injective n (torusSubMat θ))
      (torusGauge n (torusSubMat θ) (torusLastRow θ)) hα0 hα1 e₀ e₁
    exact ⟨⟨(E₀.trans piIntSumEquiv).trans (piIntCongr (evenFinsetSuccSum n).symm)⟩,
      ⟨(E₁.trans piIntSumEquiv).trans (piIntCongr (oddFinsetSuccSum n).symm)⟩⟩

/-- Universe-polymorphic isomorphism `TorusModel n θ ≃⋆ₐ[ℂ] A` from any universal
presentation of $A_\theta$ in `Type u`. -/
theorem nonempty_starAlgEquiv_torusModel.{u} {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {A : Type u} [CStarAlgebra A] (u : Fin n → unitary A)
    (hu : ∀ j k : Fin n, (u j : A) * (u k : A) = torusPhase (θ j k) • ((u k : A) * (u j : A)))
    (huniv : ∀ (B : Type u) [CStarAlgebra B] (v : Fin n → unitary B),
      (∀ j k : Fin n, (v j : B) * (v k : B) = torusPhase (θ j k) • ((v k : B) * (v j : B))) →
      ∃! φ : A →⋆ₐ[ℂ] B, ∀ j : Fin n, φ (u j : A) = (v j : B)) :
    Nonempty (TorusModel n θ ≃⋆ₐ[ℂ] A) := by
  obtain ⟨φ, hφ⟩ := torusModel_exists_lift hθ u hu
  let eLift : ULift.{u} (TorusModel n θ) ≃⋆ₐ[ℂ] TorusModel n θ :=
    ULift.starAlgEquiv ℂ (TorusModel n θ)
  let vLift : Fin n → unitary (ULift.{u} (TorusModel n θ)) :=
    fun j ↦ Unitary.mapStarAlgHom eLift.symm.toStarAlgHom (torusGen n θ j)
  have hvLift : ∀ j k : Fin n,
      (vLift j : ULift.{u} (TorusModel n θ)) * (vLift k : ULift.{u} (TorusModel n θ)) =
        torusPhase (θ j k) •
          ((vLift k : ULift.{u} (TorusModel n θ)) * (vLift j : ULift.{u} (TorusModel n θ))) := by
    intro j k; apply eLift.injective
    change (torusGen n θ j : TorusModel n θ) * (torusGen n θ k : TorusModel n θ) =
      torusPhase (θ j k) •
        ((torusGen n θ k : TorusModel n θ) * (torusGen n θ j : TorusModel n θ))
    exact torusGen_twist hθ j k
  obtain ⟨ψLift, hψLift, _⟩ := huniv (ULift.{u} (TorusModel n θ)) vLift hvLift
  let ψ : A →⋆ₐ[ℂ] TorusModel n θ := eLift.toStarAlgHom.comp ψLift
  have hψ : ∀ j : Fin n, ψ (u j : A) = (torusGen n θ j : TorusModel n θ) := fun j ↦ by
    change eLift (ψLift (u j : A)) = _; rw [hψLift j]; rfl
  have hleft : ψ.comp φ = StarAlgHom.id ℂ (TorusModel n θ) := torusModel_ext fun j ↦ by
    change ψ (φ (torusGen n θ j : _)) = (torusGen n θ j : _); rw [hφ j, hψ j]
  have hright : φ.comp ψ = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, huniq⟩ := huniv A u hu
    exact (huniq (φ.comp ψ) fun j ↦ by change φ (ψ (u j : A)) = _; rw [hψ j, hφ j]).trans
      (huniq (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
  exact ⟨{
    toFun := φ
    invFun := ψ
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul φ
    map_add' := map_add φ
    map_smul' := map_smul φ
    map_star' := map_star φ }⟩

end ElliottRankSection
end CStarAlgebra
