module

public import PaperLib.Algebra.OreExtension.Factorization
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
public import PaperLib.RingTheory.Derivation.SeparantConjugation
public import PaperLib.RingTheory.Derivation.Simple

/-!
# Linear Differential Operators, Unit Twists, Riccati Evaluation, and Operator Splittings

This module develops the structural theory of rings of linear differential operators
$R[\partial_d]$ realized as identity-twist Ore extensions `TauCeti.OreExtension (AlgHom.id k R)
d.toSigmaDerivation`, bridging differential operators with univariate differential polynomials
(`DifferentialJet.UnivariateDiffPoly R`), Lam--Leroy Riccati evaluation (`skewEval`), unit twists
$A_{\ltimes u} = u^{-1} A u$, compositional conjugation $A^\phi$, operator splittings, the
Riccati--Schwarz operators $\omega$ and $\sigma$, and canonical derivations on quadratic extensions
$R[\mathrm{i}]$ (`QuadraticAlgebra R (-1) 0`):

- **Operator ring, action, and linearization**: `LinearDiffOp`, `constOp`, `derivOp`, `evalOpHom`,
  `applyOp`, `kerSubmodule`, `toDiffPoly`, `linearPartOp`, and the Taylor linearization identity
  for $P_{+a}(y)$.
- **Logarithmic derivatives, unit twists, and Riccati evaluation**: `unitLogDeriv`, `logDerivRange`,
  `twistOp`, `twistRingEquiv`, `applyOp_unit_eq_mul_skewEval`, `coeff_zero_twistOp`, `compConjOp`,
  `compConjOpEquiv`.
- **Splittings, $\omega$/$\sigma$ maps, and $R[\mathrm{i}]$**: `splitProd`, `IsMonicSplitting`,
  `IsOperatorSplitting`, `omegaMap`, `sigmaMap`, `four_derivOp_sq_add_splits_iff`, `quadImagDeriv`,
  `wronskian`, `unitLogDeriv_quadImag_of_norm_eq_one`.

## Main declarations

- `DifferentialOperator.LinearDiffOp`, `DifferentialOperator.constOp`,
  `DifferentialOperator.derivOp`, `DifferentialOperator.evalOpHom`, `DifferentialOperator.applyOp`,
  `DifferentialOperator.kerSubmodule`.
- `DifferentialOperator.toDiffPoly`, `DifferentialOperator.linearPartOp`,
  `DifferentialOperator.evalDiffPoly_addConj_eq_add_linearPartOp`.
- `DifferentialOperator.unitLogDeriv`, `DifferentialOperator.logDerivRange`,
  `DifferentialOperator.twistOp`, `DifferentialOperator.twistRingEquiv`,
  `DifferentialOperator.compConjOp`, `DifferentialOperator.compConjOpEquiv`.
- `DifferentialOperator.splitProd`, `DifferentialOperator.IsMonicSplitting`,
  `DifferentialOperator.IsOperatorSplitting`, `DifferentialOperator.omegaMap`,
  `DifferentialOperator.sigmaMap`, `DifferentialOperator.quadImagDeriv`,
  `DifferentialOperator.wronskian`.
-/

public section

namespace DifferentialOperator

/-! ### 1. Ring of linear differential operators, operator action, and linearization -/

section ActionAndLinearization

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The ring $R[\partial_d]$ of linear differential operators over $(R, d)$, realized as the
identity-twist Ore extension `TauCeti.OreExtension (AlgHom.id k R) d.toSigmaDerivation`. -/
abbrev LinearDiffOp (d : Derivation k R R) : Type _ :=
  TauCeti.OreExtension (AlgHom.id k R) d.toSigmaDerivation

/-- Constant embedding $C : R \to+* R[\partial_d]$ of scalar coefficients into `LinearDiffOp d`. -/
noncomputable def constOp (d : Derivation k R R) : R →+* LinearDiffOp d :=
  TauCeti.OreExtension.CRingHom

theorem constOp_apply (d : Derivation k R R) (a : R) :
    constOp d a = TauCeti.OreExtension.C a := by
  exact TauCeti.OreExtension.CRingHom_eq_C a

/-- The formal differentiation indeterminate $\partial_d := X \in R[\partial_d]$. -/
noncomputable def derivOp (d : Derivation k R R) : LinearDiffOp d :=
  TauCeti.OreExtension.X

theorem derivOp_def (d : Derivation k R R) :
    derivOp d = TauCeti.OreExtension.X := by rfl

/-- Fundamental Leibniz commutation identity $\partial_d C(a) = C(a) \partial_d + C(d(a))$ in
$R[\partial_d]$. -/
theorem derivOp_mul_constOp (d : Derivation k R R) (a : R) :
    derivOp d * constOp d a = constOp d a * derivOp d + constOp d (d a) := by
  rw [derivOp_def, constOp_apply, constOp_apply, TauCeti.OreExtension.X_mul_C]
  rfl

private def mulLeftEndHom (f : R →+* S) : R →+* Module.End ℤ S where
  toFun r :=
    { toFun := fun y ↦ f r * y
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun n y ↦ by simp [zsmul_eq_mul, mul_left_comm] }
  map_one' := by ext y; simp
  map_mul' a b := by ext y; simp [mul_assoc]
  map_zero' := by ext y; simp
  map_add' a b := by ext y; simp [add_mul]

/-- Evaluation homomorphism
$\mathrm{ev}_{f, \delta} : R[\partial_d] \to+* \mathrm{End}_{\mathbb{Z}}(S)$ induced by any ring
homomorphism $f : R \to+* S$ intertwining $d$ with $\delta : S \to S$. -/
noncomputable def evalOpHom {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) : LinearDiffOp d →+* Module.End ℤ S :=
  TauCeti.OreExtension.lift (mulLeftEndHom f) (δ.restrictScalars ℤ).toLinearMap fun a ↦ by
    ext y
    change δ (f a * y) = f a * δ y + f (d a) * y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hf a]
    ring

@[simp] theorem evalOpHom_constOp_apply {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (r : R) (y : S) :
    evalOpHom hf (constOp d r) y = f r * y := by
  rw [evalOpHom, constOp_apply, TauCeti.OreExtension.lift_C]
  rfl

@[simp] theorem evalOpHom_derivOp_apply {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (y : S) :
    evalOpHom hf (derivOp d) y = δ y := by
  rw [evalOpHom, derivOp_def, TauCeti.OreExtension.lift_X]
  rfl

/-- Composition of differential operators corresponds to operator multiplication:
$\mathrm{ev}_{f, \delta}(A B)(y) = \mathrm{ev}_{f, \delta}(A)(\mathrm{ev}_{f, \delta}(B)(y))$. -/
theorem evalOpHom_mul_apply {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (A B : LinearDiffOp d) (y : S) :
    evalOpHom hf (A * B) y = evalOpHom hf A (evalOpHom hf B y) := by
  rw [map_mul]
  rfl

theorem evalOpHom_derivOp_pow_apply {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (n : ℕ) (y : S) :
    evalOpHom hf (derivOp d ^ n) y = (⇑δ)^[n] y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, evalOpHom_mul_apply, evalOpHom_derivOp_apply, ih, Function.iterate_succ_apply]

@[simp] theorem evalOpHom_monomial_apply {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (n : ℕ) (r : R) (y : S) :
    evalOpHom hf (TauCeti.OreExtension.monomial n r) y = f r * (⇑δ)^[n] y := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← constOp_apply, ← derivOp_def,
    evalOpHom_mul_apply, evalOpHom_derivOp_pow_apply, evalOpHom_constOp_apply]

/-- Self-evaluation $A(y) \in R$ of a linear differential operator $A \in R[\partial_d]$ at
$y \in R$. -/
noncomputable def applyOp (d : Derivation k R R) (A : LinearDiffOp d) (y : R) : R :=
  evalOpHom (d := d) (δ := d) (f := RingHom.id R) (fun _ ↦ rfl) A y

@[simp] theorem applyOp_zero (d : Derivation k R R) (y : R) :
    applyOp d 0 y = 0 := by simp [applyOp]

@[simp] theorem applyOp_add (d : Derivation k R R) (A B : LinearDiffOp d) (y : R) :
    applyOp d (A + B) y = applyOp d A y + applyOp d B y := by simp [applyOp]

@[simp] theorem applyOp_map_zero (d : Derivation k R R) (A : LinearDiffOp d) :
    applyOp d A 0 = 0 := by simp [applyOp]

@[simp] theorem applyOp_map_add (d : Derivation k R R) (A : LinearDiffOp d) (x y : R) :
    applyOp d A (x + y) = applyOp d A x + applyOp d A y := by simp [applyOp]

@[simp] theorem applyOp_one (d : Derivation k R R) (y : R) :
    applyOp d 1 y = y := by simp [applyOp]

@[simp] theorem applyOp_constOp (d : Derivation k R R) (r y : R) :
    applyOp d (constOp d r) y = r * y := by simp [applyOp]

@[simp] theorem applyOp_derivOp (d : Derivation k R R) (y : R) :
    applyOp d (derivOp d) y = d y := by simp [applyOp]

/-- Multiplicativity $(A B)(y) = A(B(y))$ of self-evaluation on $R$. -/
@[simp] theorem applyOp_mul (d : Derivation k R R) (A B : LinearDiffOp d) (y : R) :
    applyOp d (A * B) y = applyOp d A (applyOp d B y) := by simp [applyOp]

/-- Evaluating any operator $A \in R[\partial_d]$ at $1 \in R$ extracts its constant coefficient
$A_0$. -/
@[simp] theorem applyOp_at_one (d : Derivation k R R) (A : LinearDiffOp d) :
    applyOp d A 1 = TauCeti.OreExtension.coeff A 0 := by
  have hit0 : ∀ m : ℕ, (⇑d)^[m] (0 : R) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
  induction A using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    rw [applyOp_add, ih, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial]
    unfold applyOp
    rw [evalOpHom_monomial_apply, RingHom.id_apply]
    cases n with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply, d.map_one_eq_zero, hit0 m, mul_zero]
      simp

/-- Operators in $R[\partial_d]$ are linear over the constant subring $\ker(d)$. -/
theorem applyOp_mul_of_mem_constantSubring (d : Derivation k R R) (A : LinearDiffOp d)
    {c : R} (hc : c ∈ d.constantSubring) (y : R) :
    applyOp d A (c * y) = c * applyOp d A y := by
  rw [Derivation.mem_constantSubring_iff] at hc
  have hpow : ∀ m : ℕ, derivOp d ^ m * constOp d c = constOp d c * derivOp d ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, mul_assoc, derivOp_mul_constOp, hc, map_zero, add_zero, ← mul_assoc,
        ihm, mul_assoc]
  have hcomm : A * constOp d c = constOp d c * A := by
    induction A using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add n r p _ _ ih =>
      rw [add_mul, mul_add, ih]
      congr 1
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← constOp_apply, ← derivOp_def,
        mul_assoc, hpow n, ← mul_assoc, ← map_mul, mul_comm r c, map_mul, mul_assoc]
  calc
    applyOp d A (c * y) = applyOp d (A * constOp d c) y := by simp
    _ = applyOp d (constOp d c * A) y := by rw [hcomm]
    _ = c * applyOp d A y := by simp

/-- The kernel $\ker_R(A) = \{y \in R \mid A(y) = 0\}$ as a submodule of $R$ over
`d.constantSubring`. -/
noncomputable def kerSubmodule (d : Derivation k R R) (A : LinearDiffOp d) :
    Submodule d.constantSubring R where
  carrier := {y : R | applyOp d A y = 0}
  zero_mem' := applyOp_map_zero d A
  add_mem' {x y} hx hy := by
    change applyOp d A (x + y) = 0
    rw [applyOp_map_add, hx, hy, add_zero]
  smul_mem' c y hy := by
    change applyOp d A ((c : R) * y) = 0
    rw [applyOp_mul_of_mem_constantSubring d A c.2 y, hy, mul_zero]

@[simp] theorem mem_kerSubmodule_iff {d : Derivation k R R} {A : LinearDiffOp d} {y : R} :
    y ∈ kerSubmodule d A ↔ applyOp d A y = 0 := by rfl

/-- Right factors have smaller or equal kernel: $\ker_R(B) \subseteq \ker_R(A B)$. -/
theorem kerSubmodule_le_of_mul (d : Derivation k R R) (A B : LinearDiffOp d) :
    kerSubmodule d B ≤ kerSubmodule d (A * B) := by
  intro y hy
  rw [mem_kerSubmodule_iff] at hy ⊢
  rw [applyOp_mul, hy, applyOp_map_zero]

/-- Canonical $R$-linear embedding $A \mapsto P_A(Y) = \sum_n C(a_n) Y^{(n)}$ of linear differential
operators into univariate differential polynomials. -/
noncomputable def toDiffPoly (d : Derivation k R R) :
    LinearDiffOp d →ₗ[R] DifferentialJet.UnivariateDiffPoly R :=
  (Finsupp.lsum R fun n : ℕ ↦
    (LinearMap.lsmul R (DifferentialJet.UnivariateDiffPoly R)).flip
      (DifferentialJet.jetVar R n)).comp
    TauCeti.OreExtension.leftCoeffLinearEquiv.toLinearMap

@[simp] theorem toDiffPoly_monomial (d : Derivation k R R) (n : ℕ) (r : R) :
    toDiffPoly d (TauCeti.OreExtension.monomial n r) =
      MvPolynomial.C r * DifferentialJet.jetVar R n := by
  have h : (TauCeti.OreExtension.monomial n r : LinearDiffOp d).toFinsupp =
      Finsupp.single n r := by
    ext m
    rw [← TauCeti.OreExtension.coeff_def, TauCeti.OreExtension.coeff_monomial,
      Finsupp.single_apply]
  simp [toDiffPoly, h, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Differential-polynomial evaluation of $P_A(Y)$ coincides with operator evaluation of $A$. -/
@[simp] theorem evalDiffPoly_toDiffPoly {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (y : S) (A : LinearDiffOp d) :
    DifferentialJet.evalDiffPoly f δ y (toDiffPoly d A) = evalOpHom hf A y := by
  induction A using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    rw [map_add, map_add, map_add (evalOpHom hf), LinearMap.add_apply, ih, toDiffPoly_monomial,
      map_mul, DifferentialJet.evalDiffPoly_C, DifferentialJet.evalDiffPoly_jetVar,
      evalOpHom_monomial_apply]

/-- Linear-part operator $L_P \in R[\partial_d]$ extracted from the homogeneous degree-$1$
monomials of $P \in R\{Y\}$. -/
noncomputable def linearPartOp (d : Derivation k R R)
    (P : DifferentialJet.UnivariateDiffPoly R) : LinearDiffOp d :=
  ∑ s ∈ P.support,
    if s.degree = 1 then TauCeti.OreExtension.monomial (s.support.sup Prod.snd) (P.coeff s) else 0

private lemma eq_single_of_degree_eq_one {s : (Unit × ℕ) →₀ ℕ} (hs : s.degree = 1) :
    s = Finsupp.single ((), s.support.sup Prod.snd) 1 := by
  have hne : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hsum : ∑ q ∈ s.support, s q = 1 := hs
  have hsub : s.support = {p} := by
    ext q
    simp only [Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, fun hqp ↦ hqp ▸ hp⟩
    by_contra hqp
    have hge : s p + s q ≤ ∑ x ∈ s.support, s x := by
      classical
      have hpair : ({p, q} : Finset (Unit × ℕ)) ⊆ s.support := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp
        · exact Finset.mem_singleton.mp hx' ▸ hq
      calc
        s p + s q = ∑ x ∈ ({p, q} : Finset (Unit × ℕ)), s x := by
          rw [Finset.sum_pair (Ne.symm hqp)]
        _ ≤ ∑ x ∈ s.support, s x := Finset.sum_le_sum_of_subset hpair
    have hsp : 1 ≤ s p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hsq : 1 ≤ s q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
    omega
  have hsp1 : s p = 1 := by rw [hsub, Finset.sum_singleton] at hsum; exact hsum
  have hsup : s.support.sup Prod.snd = p.2 := by rw [hsub, Finset.sup_singleton]
  ext q
  have hqu : q = ((), q.2) := rfl
  rw [hsup, hqu]
  by_cases hm : q.2 = p.2
  · have hpq : ((), q.2) = p := by
      have hpu : p = ((), p.2) := rfl
      rw [hpu, hm]
    rw [hpq, hsp1]
    have hpu : p = ((), p.2) := rfl
    conv_rhs => rw [← hpu]
    exact (Finsupp.single_eq_same).symm
  · have hne_p : (((), q.2) : Unit × ℕ) ≠ p := fun h ↦ hm (congrArg Prod.snd h)
    have hnot : ((), q.2) ∉ s.support := by rw [hsub, Finset.mem_singleton]; exact hne_p
    rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_apply]
    simp [Ne.symm hm]

/-- Embedding $L_P$ back into $R\{Y\}$ recovers the homogeneous degree-$1$ part $P_1$. -/
@[simp] theorem toDiffPoly_linearPartOp (d : Derivation k R R)
    (P : DifferentialJet.UnivariateDiffPoly R) :
    toDiffPoly d (linearPartOp d P) = DifferentialJet.homogPart 1 P := by
  classical
  rw [linearPartOp, map_sum, DifferentialJet.homogPart_def,
    MvPolynomial.homogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  by_cases hdeg : s.degree = 1
  · simp only [hdeg, ↓reduceIte, toDiffPoly_monomial]
    have hs_eq := eq_single_of_degree_eq_one hdeg
    let n := s.support.sup Prod.snd
    have hmon : (MvPolynomial.monomial s (P.coeff s) : DifferentialJet.UnivariateDiffPoly R) =
        MvPolynomial.C (P.coeff s) * DifferentialJet.jetVar R n := by
      rw [MvPolynomial.monomial_eq]
      congr 1
      rw [hs_eq, Finsupp.prod_single_index (by simp), pow_one, DifferentialJet.jetVar_def]
    exact hmon.symm
  · simp [hdeg]

/-- Evaluating the linear-part operator $L_P$ agrees with evaluating the homogeneous degree-$1$
part $P_1$. -/
@[simp] theorem evalOpHom_linearPartOp {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (y : S)
    (P : DifferentialJet.UnivariateDiffPoly R) :
    evalOpHom hf (linearPartOp d P) y =
      DifferentialJet.evalDiffPoly f δ y (DifferentialJet.homogPart 1 P) := by
  rw [← evalDiffPoly_toDiffPoly hf, toDiffPoly_linearPartOp]

/-- Taylor linearization decomposition of $P_{+a}(y) = P(f(a) + y)$ into constant value $P(f(a))$,
linear operator term $L_{P_{+a}}(y)$, and superlinear remainder $(P_{+a})_{>1}(y)$. -/
theorem evalDiffPoly_addConj_eq_add_linearPartOp {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (a : R) (y : S)
    (P : DifferentialJet.UnivariateDiffPoly R) :
    DifferentialJet.evalDiffPoly f δ y (DifferentialJet.addConj d a P) =
      DifferentialJet.evalDiffPoly f δ (f a) P +
        evalOpHom hf (linearPartOp d (DifferentialJet.addConj d a P)) y +
        DifferentialJet.evalDiffPoly f δ y
          (DifferentialJet.superlinearPart (DifferentialJet.addConj d a P)) := by
  let Q := DifferentialJet.addConj d a P
  have hQ := congrArg (DifferentialJet.evalDiffPoly f δ y)
    (DifferentialJet.eq_homogPart_zero_add_one_add_superlinearPart Q).symm
  change DifferentialJet.evalDiffPoly f δ y Q = _
  rw [hQ, map_add, map_add, DifferentialJet.homogPart_zero, DifferentialJet.evalDiffPoly_C,
    ← evalOpHom_linearPartOp hf]
  congr 2
  have hz : ∀ m : ℕ, (⇑δ)^[m + 1] (0 : S) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ r ihr => rw [Function.iterate_succ_apply', ihr, map_zero]
  have h0 : f (MvPolynomial.constantCoeff Q) = DifferentialJet.evalDiffPoly f δ 0 Q := by
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X Q₁ p ih =>
      rcases p with ⟨⟨⟩, n⟩
      rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, map_mul,
        ← DifferentialJet.jetVar_def, DifferentialJet.evalDiffPoly_jetVar]
      cases n with
      | zero => simp
      | succ m => rw [hz m, mul_zero]
  rw [h0, DifferentialJet.evalDiffPoly_addConj hf, add_zero]

end ActionAndLinearization

/-! ### 2. Logarithmic derivatives, unit twists, Riccati evaluation, and compositional conjugation
-/

section TwistAndCompConj

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Logarithmic derivative $u^\dagger := u^{-1} d(u) \in R$ of a unit $u \in R^\times$. -/
def unitLogDeriv (d : Derivation k R R) (u : Rˣ) : R :=
  (↑u⁻¹ : R) * d (u : R)

theorem unitLogDeriv_def (d : Derivation k R R) (u : Rˣ) :
    unitLogDeriv d u = (↑u⁻¹ : R) * d (u : R) := by rfl

@[simp] theorem unitLogDeriv_one (d : Derivation k R R) :
    unitLogDeriv d 1 = 0 := by simp [unitLogDeriv]

/-- Logarithmic derivative converts multiplication of units into addition:
$(u v)^\dagger = u^\dagger + v^\dagger$. -/
@[simp] theorem unitLogDeriv_mul (d : Derivation k R R) (u v : Rˣ) :
    unitLogDeriv d (u * v) = unitLogDeriv d u + unitLogDeriv d v := by
  simp only [unitLogDeriv, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  calc
    (↑v⁻¹ : R) * (↑u⁻¹ : R) * ((u : R) * d (v : R) + (v : R) * d (u : R)) =
        ((↑u⁻¹ : R) * (u : R)) * ((↑v⁻¹ : R) * d (v : R)) +
          ((↑v⁻¹ : R) * (v : R)) * ((↑u⁻¹ : R) * d (u : R)) := by ring
    _ = unitLogDeriv d u + unitLogDeriv d v := by
      rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul, add_comm]
      rfl

@[simp] theorem unitLogDeriv_inv (d : Derivation k R R) (u : Rˣ) :
    unitLogDeriv d u⁻¹ = -unitLogDeriv d u := by
  have h := unitLogDeriv_mul d u u⁻¹
  rw [mul_inv_cancel, unitLogDeriv_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp] theorem unitLogDeriv_pow (d : Derivation k R R) (u : Rˣ) (n : ℕ) :
    unitLogDeriv d (u ^ n) = n • unitLogDeriv d u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, unitLogDeriv_mul, ih, succ_nsmul]

/-- Bundled additive homomorphism $u \mapsto u^\dagger : \mathrm{Additive}(R^\times) \to+ R$. -/
def unitLogDerivAddHom (d : Derivation k R R) : Additive Rˣ →+ R where
  toFun u := unitLogDeriv d (Additive.toMul u)
  map_zero' := unitLogDeriv_one d
  map_add' u v := unitLogDeriv_mul d (Additive.toMul u) (Additive.toMul v)

/-- The additive subgroup $(R^\times)^\dagger \subseteq R$ of logarithmic derivatives of units. -/
def logDerivRange (d : Derivation k R R) : AddSubgroup R :=
  (unitLogDerivAddHom d).range

@[simp] theorem mem_logDerivRange_iff {d : Derivation k R R} {a : R} :
    a ∈ logDerivRange d ↔ ∃ u : Rˣ, unitLogDeriv d u = a := by rfl

/-- Unit twist $A_{\ltimes u} := C(u^{-1}) A C(u) \in R[\partial_d]$ of a linear differential
operator $A$ by $u \in R^\times$. -/
noncomputable def twistOp (d : Derivation k R R) (u : Rˣ) (A : LinearDiffOp d) :
    LinearDiffOp d :=
  constOp d (↑u⁻¹ : R) * A * constOp d (u : R)

theorem twistOp_def (d : Derivation k R R) (u : Rˣ) (A : LinearDiffOp d) :
    twistOp d u A = constOp d (↑u⁻¹ : R) * A * constOp d (u : R) := by rfl

@[simp] theorem twistOp_zero (d : Derivation k R R) (u : Rˣ) :
    twistOp d u 0 = 0 := by simp [twistOp]

@[simp] theorem twistOp_one_op (d : Derivation k R R) (u : Rˣ) :
    twistOp d u 1 = 1 := by
  rw [twistOp, mul_one, ← map_mul, Units.inv_mul, map_one]

@[simp] theorem twistOp_add (d : Derivation k R R) (u : Rˣ) (A B : LinearDiffOp d) :
    twistOp d u (A + B) = twistOp d u A + twistOp d u B := by
  simp [twistOp, mul_add, add_mul]

@[simp] theorem twistOp_sub (d : Derivation k R R) (u : Rˣ) (A B : LinearDiffOp d) :
    twistOp d u (A - B) = twistOp d u A - twistOp d u B := by
  simp [twistOp, mul_sub, sub_mul]

@[simp] theorem twistOp_mul (d : Derivation k R R) (u : Rˣ) (A B : LinearDiffOp d) :
    twistOp d u (A * B) = twistOp d u A * twistOp d u B := by
  have hu : constOp d (u : R) * constOp d (↑u⁻¹ : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc
    twistOp d u (A * B) = constOp d (↑u⁻¹ : R) * A * 1 * B * constOp d (u : R) := by
      simp [twistOp, mul_assoc]
    _ = constOp d (↑u⁻¹ : R) * A * (constOp d (u : R) * constOp d (↑u⁻¹ : R)) * B *
        constOp d (u : R) := by rw [hu]
    _ = twistOp d u A * twistOp d u B := by simp [twistOp, mul_assoc]

@[simp] theorem twistOp_one_unit (d : Derivation k R R) (A : LinearDiffOp d) :
    twistOp d 1 A = A := by simp [twistOp]

/-- Iterated unit twisting satisfies $(A_{\ltimes u})_{\ltimes v} = A_{\ltimes u v}$. -/
@[simp] theorem twistOp_twistOp (d : Derivation k R R) (u v : Rˣ) (A : LinearDiffOp d) :
    twistOp d v (twistOp d u A) = twistOp d (u * v) A := by
  simp only [twistOp, mul_inv_rev, Units.val_mul, map_mul, mul_assoc]

/-- Unit twist bundled as a ring automorphism of `LinearDiffOp d`. -/
noncomputable def twistRingEquiv (d : Derivation k R R) (u : Rˣ) :
    LinearDiffOp d ≃+* LinearDiffOp d where
  toFun := twistOp d u
  invFun := twistOp d u⁻¹
  left_inv A := by rw [twistOp_twistOp, mul_inv_cancel, twistOp_one_unit]
  right_inv A := by rw [twistOp_twistOp, inv_mul_cancel, twistOp_one_unit]
  map_mul' := twistOp_mul d u
  map_add' := twistOp_add d u

@[simp] theorem twistOp_constOp (d : Derivation k R R) (u : Rˣ) (r : R) :
    twistOp d u (constOp d r) = constOp d r := by
  rw [twistOp, ← map_mul, ← map_mul, mul_comm (↑u⁻¹ : R) r, mul_assoc, Units.inv_mul, mul_one]

@[simp] theorem twistOp_derivOp (d : Derivation k R R) (u : Rˣ) :
    twistOp d u (derivOp d) = derivOp d + constOp d (unitLogDeriv d u) := by
  rw [twistOp, mul_assoc, derivOp_mul_constOp, mul_add, ← mul_assoc, ← map_mul, Units.inv_mul,
    map_one, one_mul, ← map_mul]
  rfl

/-- Twisting a first-order factor $\partial_d - C(g)$ shifts $g$ by $u^\dagger$:
$(\partial_d - C(g))_{\ltimes u} = \partial_d - C(g - u^\dagger)$. -/
theorem twistOp_derivOp_sub_constOp (d : Derivation k R R) (u : Rˣ) (g : R) :
    twistOp d u (derivOp d - constOp d g) = derivOp d - constOp d (g - unitLogDeriv d u) := by
  rw [twistOp_sub, twistOp_derivOp, twistOp_constOp, map_sub]
  abel

/-- Evaluation law for twisted operators:
$\mathrm{ev}_{f, \delta}(A_{\ltimes u})(y) = f(u^{-1})\, \mathrm{ev}_{f, \delta}(A)(f(u) y)$. -/
@[simp] theorem evalOpHom_twistOp {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (u : Rˣ) (A : LinearDiffOp d) (y : S) :
    evalOpHom hf (twistOp d u A) y = f (↑u⁻¹ : R) * evalOpHom hf A (f (u : R) * y) := by
  rw [twistOp, evalOpHom_mul_apply, evalOpHom_mul_apply, evalOpHom_constOp_apply,
    evalOpHom_constOp_apply]

/-- Riccati evaluation identity: for any $A \in R[\partial_d]$ and unit $u \in R^\times$,
$A(u) = u \cdot \mathrm{Ri}(A)(u^\dagger)$ where $\mathrm{Ri}(A)$ is Lam--Leroy `skewEval`. -/
theorem applyOp_unit_eq_mul_skewEval (d : Derivation k R R) (A : LinearDiffOp d) (u : Rˣ) :
    applyOp d A (u : R) =
      (u : R) * TauCeti.OreExtension.skewEval (unitLogDeriv d u) A := by
  let g := unitLogDeriv d u
  have hrem := (TauCeti.OreExtension.divByXSubC_mul_X_sub_C_add g A).symm
  conv_lhs => rw [hrem]
  rw [applyOp_add, applyOp_mul]
  have hkill : applyOp d (TauCeti.OreExtension.X - TauCeti.OreExtension.C g) (u : R) = 0 := by
    rw [← derivOp_def, ← constOp_apply]
    unfold applyOp
    rw [map_sub, LinearMap.sub_apply, evalOpHom_derivOp_apply, evalOpHom_constOp_apply,
      RingHom.id_apply]
    change d (u : R) - ((↑u⁻¹ : R) * d (u : R)) * (u : R) = 0
    have hu : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
    calc
      d (u : R) - ((↑u⁻¹ : R) * d (u : R)) * (u : R) =
          d (u : R) - ((↑u⁻¹ : R) * (u : R)) * d (u : R) := by ring
      _ = 0 := by rw [hu, one_mul, sub_self]
  rw [hkill, applyOp_map_zero, zero_add, ← constOp_apply, applyOp_constOp, mul_comm]

/-- The degree-$0$ coefficient $(A_{\ltimes u})_0$ of the twisted operator equals the Riccati
evaluation $\mathrm{Ri}(A)(u^\dagger)$. -/
theorem coeff_zero_twistOp (d : Derivation k R R) (A : LinearDiffOp d) (u : Rˣ) :
    TauCeti.OreExtension.coeff (twistOp d u A) 0 =
      TauCeti.OreExtension.skewEval (unitLogDeriv d u) A := by
  rw [← applyOp_at_one]
  unfold applyOp
  rw [evalOpHom_twistOp, RingHom.id_apply, RingHom.id_apply, mul_one]
  change (↑u⁻¹ : R) * applyOp d A (u : R) = _
  rw [applyOp_unit_eq_mul_skewEval, ← mul_assoc, Units.inv_mul, one_mul]

/-- Compositional conjugation $A \mapsto A^\phi : R[\partial_d] \toₐ[k] R[\partial_{\phi^{-1} d}]$
sending constants $C(a) \mapsto C(a)$ and $\partial_d \mapsto C(\phi) \partial_{\phi^{-1} d}$. -/
noncomputable def compConjOp (d : Derivation k R R) (φ : Rˣ) :
    LinearDiffOp d →ₐ[k] LinearDiffOp ((↑φ⁻¹ : R) • d) :=
  let δ := (↑φ⁻¹ : R) • d
  TauCeti.OreExtension.liftAlgHom TauCeti.OreExtension.CAlgHom
    (TauCeti.OreExtension.C (σ := AlgHom.id k R) (δ := δ.toSigmaDerivation) (φ : R) *
      TauCeti.OreExtension.X) fun a ↦ by
      simp only [TauCeti.OreExtension.CAlgHom_eq_C, ← constOp_apply, ← derivOp_def,
        AlgHom.id_apply, Derivation.toSigmaDerivation_apply]
      rw [mul_assoc, derivOp_mul_constOp, mul_add, ← mul_assoc, ← map_mul, mul_comm (φ : R) a,
        map_mul, mul_assoc, ← map_mul]
      congr 2
      calc
        (φ : R) * (δ a) = ((φ : R) * (↑φ⁻¹ : R)) * d a := by
          change (φ : R) * ((↑φ⁻¹ : R) * d a) = _; ring
        _ = d a := by rw [Units.mul_inv, one_mul]

@[simp] theorem compConjOp_constOp (d : Derivation k R R) (φ : Rˣ) (a : R) :
    compConjOp d φ (constOp d a) = constOp ((↑φ⁻¹ : R) • d) a := by
  rw [constOp_apply, constOp_apply]
  exact (TauCeti.OreExtension.liftAlgHom_C _ _ _ a).trans
    (TauCeti.OreExtension.CAlgHom_eq_C a)

@[simp] theorem compConjOp_derivOp (d : Derivation k R R) (φ : Rˣ) :
    compConjOp d φ (derivOp d) =
      constOp ((↑φ⁻¹ : R) • d) (φ : R) * derivOp ((↑φ⁻¹ : R) • d) := by
  rw [derivOp_def, constOp_apply, derivOp_def]
  exact TauCeti.OreExtension.liftAlgHom_X _ _ _

private lemma smul_inv_smul_sigmaDerivation (d : Derivation k R R) (φ : Rˣ) (r : R) :
    (AlgHom.id k R) ((((↑(φ⁻¹)⁻¹ : R) • ((↑φ⁻¹ : R) • d)).toSigmaDerivation) r) =
      d.toSigmaDerivation ((AlgHom.id k R) r) := by
  change (↑(φ⁻¹)⁻¹ : R) * ((↑φ⁻¹ : R) * d r) = d r
  rw [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]

private noncomputable def compConjCastBack (d : Derivation k R R) (φ : Rˣ) :
    LinearDiffOp ((↑(φ⁻¹)⁻¹ : R) • ((↑φ⁻¹ : R) • d)) →ₐ[k] LinearDiffOp d :=
  TauCeti.OreExtension.mapAlgHom (AlgHom.id k R) (fun _ ↦ rfl)
    (smul_inv_smul_sigmaDerivation d φ)

private lemma compConjCastBack_constOp (d : Derivation k R R) (φ : Rˣ) (a : R) :
    compConjCastBack d φ (constOp _ a) = constOp d a := by
  rw [compConjCastBack, constOp_apply, constOp_apply, TauCeti.OreExtension.mapAlgHom_C]
  rfl

private lemma compConjCastBack_derivOp (d : Derivation k R R) (φ : Rˣ) :
    compConjCastBack d φ (derivOp _) = derivOp d := by
  rw [compConjCastBack, derivOp_def, derivOp_def, TauCeti.OreExtension.mapAlgHom_X]

/-- Compositional conjugation as a $k$-algebra equivalence
$R[\partial_d] \simeq_{\mathrm{alg}} R[\partial_{\phi^{-1} d}]$. -/
noncomputable def compConjOpEquiv (d : Derivation k R R) (φ : Rˣ) :
    LinearDiffOp d ≃ₐ[k] LinearDiffOp ((↑φ⁻¹ : R) • d) :=
  let δ := (↑φ⁻¹ : R) • d
  AlgEquiv.ofAlgHom (compConjOp d φ) ((compConjCastBack d φ).comp (compConjOp δ φ⁻¹))
    (TauCeti.OreExtension.algHom_ext
      (fun a ↦ by
        dsimp only [δ]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, ← constOp_apply,
          compConjOp_constOp, compConjCastBack_constOp, compConjOp_constOp])
      (by
        dsimp only [δ]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, ← derivOp_def,
          compConjOp_derivOp, map_mul, compConjCastBack_constOp, compConjCastBack_derivOp,
          map_mul, compConjOp_constOp, compConjOp_derivOp, ← mul_assoc, ← map_mul,
          Units.inv_mul, map_one, one_mul]))
    (TauCeti.OreExtension.algHom_ext
      (fun a ↦ by
        dsimp only [δ]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, ← constOp_apply,
          compConjOp_constOp, compConjOp_constOp, compConjCastBack_constOp])
      (by
        dsimp only [δ]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, ← derivOp_def,
          compConjOp_derivOp, map_mul, compConjOp_constOp, compConjOp_derivOp,
          map_mul, compConjCastBack_constOp, map_mul, compConjCastBack_constOp,
          compConjCastBack_derivOp, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]))

/-- Evaluation invariance $(A^\phi)(y) = A(y)$ under compositional conjugation. -/
@[simp] theorem evalOpHom_compConjOp {d : Derivation k R R} {δ : Derivation k S S}
    {f : R →+* S} (hf : ∀ r : R, f (d r) = δ (f r)) (φ : Rˣ) (A : LinearDiffOp d) (y : S) :
    evalOpHom
      (d := (↑φ⁻¹ : R) • d)
      (δ := (↑(Units.map f.toMonoidHom φ)⁻¹ : S) • δ)
      (f := f)
      (fun r ↦ by
        have hinv : f (↑φ⁻¹ : R) = (↑(Units.map f.toMonoidHom φ)⁻¹ : S) :=
          congrArg Units.val (map_inv (Units.map f.toMonoidHom) φ)
        change f ((↑φ⁻¹ : R) * d r) = (↑(Units.map f.toMonoidHom φ)⁻¹ : S) * δ (f r)
        rw [map_mul, hinv, hf r])
      (compConjOp d φ A) y = evalOpHom hf A y := by
  let ψ : Sˣ := Units.map f.toMonoidHom φ
  let hf' : ∀ r : R, f (((↑φ⁻¹ : R) • d) r) = (((↑ψ⁻¹ : S) • δ) : Derivation k S S) (f r) :=
    fun r ↦ by
      have hinv : f (↑φ⁻¹ : R) = (↑ψ⁻¹ : S) :=
        congrArg Units.val (map_inv (Units.map f.toMonoidHom) φ)
      change f ((↑φ⁻¹ : R) * d r) = (↑ψ⁻¹ : S) * δ (f r)
      rw [map_mul, hinv, hf r]
  have hhom : (evalOpHom hf').comp (compConjOp d φ).toRingHom = evalOpHom hf := by
    apply TauCeti.OreExtension.ringHom_ext
    · intro a
      ext z
      simp [← constOp_apply]
    · ext z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← derivOp_def,
        compConjOp_derivOp, evalOpHom_mul_apply, evalOpHom_constOp_apply,
        evalOpHom_derivOp_apply]
      change f (φ : R) * ((↑ψ⁻¹ : S) * δ z) = δ z
      have hψ : f (φ : R) * (↑ψ⁻¹ : S) = 1 := Units.mul_inv ψ
      rw [← mul_assoc, hψ, one_mul]
  exact LinearMap.congr_fun (RingHom.congr_fun hhom A) y

/-- Compositional conjugation commutes with unit twisting: $(A_{\ltimes u})^\phi =
(A^\phi)_{\ltimes u}$. -/
theorem compConjOp_twistOp (d : Derivation k R R) (φ u : Rˣ) (A : LinearDiffOp d) :
    compConjOp d φ (twistOp d u A) = twistOp ((↑φ⁻¹ : R) • d) u (compConjOp d φ A) := by
  simp [twistOp, map_mul]

end TwistAndCompConj

/-! ### 3. Operator splittings, Riccati--Schwarz maps, and quadratic differential algebras -/

section SplittingsAndQuadratic

open scoped QuadraticAlgebra

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Ordered product $\Pi_d([g_1, \dots, g_r]) = (\partial_d - C(g_1)) \cdots (\partial_d - C(g_r))$
in `LinearDiffOp d`. -/
noncomputable def splitProd (d : Derivation k R R) (gs : List R) : LinearDiffOp d :=
  (gs.map fun g ↦ derivOp d - constOp d g).prod

@[simp] theorem splitProd_nil (d : Derivation k R R) :
    splitProd d [] = 1 := by rfl

@[simp] theorem splitProd_cons (d : Derivation k R R) (g : R) (gs : List R) :
    splitProd d (g :: gs) = (derivOp d - constOp d g) * splitProd d gs := by
  simp [splitProd]

@[simp] theorem splitProd_append (d : Derivation k R R) (gs₁ gs₂ : List R) :
    splitProd d (gs₁ ++ gs₂) = splitProd d gs₁ * splitProd d gs₂ := by
  simp [splitProd]

/-- A nonempty list `gs` is a *monic splitting* of $A \in R[\partial_d]$ if $A = \Pi_d(gs)$. -/
def IsMonicSplitting (d : Derivation k R R) (A : LinearDiffOp d) (gs : List R) : Prop :=
  gs ≠ [] ∧ A = splitProd d gs

theorem isMonicSplitting_iff {d : Derivation k R R} {A : LinearDiffOp d} {gs : List R} :
    IsMonicSplitting d A gs ↔ gs ≠ [] ∧ A = splitProd d gs := by rfl

/-- A nonempty list `gs` is an *operator splitting* of $B \in R[\partial_d]$ if
$B = C(b) \Pi_d(gs)$ for some unit $b \in R^\times$. -/
def IsOperatorSplitting (d : Derivation k R R) (B : LinearDiffOp d) (gs : List R) : Prop :=
  ∃ b : Rˣ, gs ≠ [] ∧ B = constOp d (b : R) * splitProd d gs

theorem isOperatorSplitting_iff {d : Derivation k R R} {B : LinearDiffOp d} {gs : List R} :
    IsOperatorSplitting d B gs ↔
      ∃ b : Rˣ, gs ≠ [] ∧ B = constOp d (b : R) * splitProd d gs := by rfl

/-- Unit twisting shifts every root in `splitProd` by $-u^\dagger$:
$\Pi_d([g_1, \dots, g_r])_{\ltimes u} = \Pi_d([g_1 - u^\dagger, \dots, g_r - u^\dagger])$. -/
@[simp] theorem splitProd_twistOp (d : Derivation k R R) (u : Rˣ) (gs : List R) :
    twistOp d u (splitProd d gs) = splitProd d (gs.map fun g ↦ g - unitLogDeriv d u) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [splitProd_cons, twistOp_mul, twistOp_derivOp_sub_constOp, ih, List.map_cons,
      splitProd_cons]

/-- If `gs` is an operator splitting of $B$, then `gs.map (· - u^\dagger)` is an operator splitting
of $B_{\ltimes u}$. -/
theorem IsOperatorSplitting.twistOp {d : Derivation k R R} {B : LinearDiffOp d} {gs : List R}
    (h : IsOperatorSplitting d B gs) (u : Rˣ) :
    IsOperatorSplitting d (DifferentialOperator.twistOp d u B)
      (gs.map fun g ↦ g - unitLogDeriv d u) := by
  rcases h with ⟨b, hne, rfl⟩
  refine ⟨b, by simpa using hne, ?_⟩
  rw [twistOp_mul, twistOp_constOp, splitProd_twistOp]

/-- The Riccati--Schwarz quadratic differential map $\omega_d(z) := -(2 d(z) + z^2)$. -/
def omegaMap (d : Derivation k R R) (z : R) : R :=
  -(2 * d z + z ^ 2)

theorem omegaMap_def (d : Derivation k R R) (z : R) :
    omegaMap d z = -(2 * d z + z ^ 2) := by rfl

/-- The oscillatory companion map $\sigma_d(y) := \omega_d(-y^\dagger) + y^2$ on $R^\times$. -/
def sigmaMap (d : Derivation k R R) (y : Rˣ) : R :=
  omegaMap d (-unitLogDeriv d y) + (y : R) ^ 2

theorem sigmaMap_def (d : Derivation k R R) (y : Rˣ) :
    sigmaMap d y = omegaMap d (-unitLogDeriv d y) + (y : R) ^ 2 := by rfl

/-- Classical operator factorization $(2 \partial_d + C(z))(2 \partial_d - C(z)) =
4 \partial_d^2 + C(\omega_d(z))$. -/
theorem two_derivOp_add_mul_sub (d : Derivation k R R) (z : R) :
    (2 * derivOp d + constOp d z) * (2 * derivOp d - constOp d z) =
      4 * derivOp d ^ 2 + constOp d (omegaMap d z) := by
  have h2 : (2 : LinearDiffOp d) = constOp d 2 := (map_ofNat (constOp d) 2).symm
  have h4 : (4 : LinearDiffOp d) = constOp d 4 := (map_ofNat (constOp d) 4).symm
  rw [h2, h4]
  calc
    (constOp d 2 * derivOp d + constOp d z) * (constOp d 2 * derivOp d - constOp d z) =
        constOp d 2 * (derivOp d * constOp d 2) * derivOp d -
          constOp d 2 * (derivOp d * constOp d z) +
          constOp d z * constOp d 2 * derivOp d - constOp d z * constOp d z := by
      noncomm_ring
    _ = constOp d 4 * derivOp d ^ 2 + constOp d (omegaMap d z) := by
      have hd2 : d (2 : R) = 0 := d.map_ofNat 2
      rw [derivOp_mul_constOp, hd2, map_zero, add_zero, derivOp_mul_constOp, mul_add]
      simp only [← mul_assoc, ← map_mul, omegaMap, map_neg, map_add, sq]
      have h22 : (2 : R) * 2 = 4 := by norm_num
      have hz2 : z * 2 = 2 * z := mul_comm z 2
      rw [h22, hz2]
      abel

/-- Over any differential field $K$ with $(2 : K) \ne 0$, the second-order operator
$4 \partial_d^2 + C(f)$ admits a length-$2$ operator splitting over $K$ if and only if
$f \in \mathrm{Set.range}(\omega_d)$. -/
theorem four_derivOp_sq_add_splits_iff {K : Type*} [Field K] [Algebra k K] [NeZero (2 : K)]
    (d : Derivation k K K) (f : K) :
    (∃ g₁ g₂ : K, IsOperatorSplitting d (4 * derivOp d ^ 2 + constOp d f) [g₁, g₂]) ↔
      f ∈ Set.range (omegaMap d) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  constructor
  · rintro ⟨g₁, g₂, b, -, hfac⟩
    simp only [splitProd_cons, splitProd_nil, mul_one] at hfac
    have hprod : (derivOp d - constOp d g₁) * (derivOp d - constOp d g₂) =
        derivOp d ^ 2 - constOp d (g₁ + g₂) * derivOp d + constOp d (g₁ * g₂ - d g₂) := by
      calc
        (derivOp d - constOp d g₁) * (derivOp d - constOp d g₂) =
            derivOp d ^ 2 - derivOp d * constOp d g₂ - constOp d g₁ * derivOp d +
              constOp d g₁ * constOp d g₂ := by
          rw [sq]; noncomm_ring
        _ = derivOp d ^ 2 - constOp d (g₁ + g₂) * derivOp d + constOp d (g₁ * g₂ - d g₂) := by
          rw [derivOp_mul_constOp, ← map_mul, map_add, map_sub]
          noncomm_ring
    rw [hprod] at hfac
    have h4C : (4 : LinearDiffOp d) = TauCeti.OreExtension.C (4 : K) := by
      rw [← constOp_apply]
      exact (map_ofNat (constOp d) 4).symm
    have hlhs : 4 * derivOp d ^ 2 + constOp d f =
        TauCeti.OreExtension.monomial 2 4 + TauCeti.OreExtension.monomial 0 f := by
      rw [h4C, derivOp_def, TauCeti.OreExtension.C_mul_X_pow_eq_monomial, constOp_apply,
        TauCeti.OreExtension.monomial_zero_left]
    have hrhs : constOp d (b : K) *
        (derivOp d ^ 2 - constOp d (g₁ + g₂) * derivOp d + constOp d (g₁ * g₂ - d g₂)) =
        TauCeti.OreExtension.monomial 2 (b : K) +
          TauCeti.OreExtension.monomial 1 (-(b : K) * (g₁ + g₂)) +
          TauCeti.OreExtension.monomial 0 ((b : K) * (g₁ * g₂ - d g₂)) := by
      rw [mul_add, mul_sub, ← mul_assoc, ← map_mul, ← map_mul, constOp_apply, constOp_apply,
        constOp_apply, derivOp_def, TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
        ← pow_one TauCeti.OreExtension.X, TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
        TauCeti.OreExtension.monomial_zero_left, sub_eq_add_neg,
        ← map_neg (TauCeti.OreExtension.monomial 1), neg_mul]
    rw [hlhs, hrhs] at hfac
    have hc2 := congrArg (fun p ↦ TauCeti.OreExtension.coeff p 2) hfac
    have hc1 := congrArg (fun p ↦ TauCeti.OreExtension.coeff p 1) hfac
    have hc0 := congrArg (fun p ↦ TauCeti.OreExtension.coeff p 0) hfac
    simp only [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial] at hc2 hc1 hc0
    have hb4 : (b : K) = 4 := by simpa using hc2.symm
    have hg12 : g₁ + g₂ = 0 := by
      have h0 : -(4 : K) * (g₁ + g₂) = 0 := by simpa [hb4] using hc1.symm
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr h4)
    have hg1 : g₁ = -g₂ := eq_neg_of_add_eq_zero_left hg12
    have hf_eq : f = 4 * (-g₂ * g₂ - d g₂) := by simpa [hb4, hg1] using hc0
    refine ⟨2 * g₂, ?_⟩
    have hd2g : d (2 * g₂) = 2 * d g₂ := by
      have hd2 : d (2 : K) = 0 := d.map_ofNat 2
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd2, mul_zero, add_zero]
    rw [omegaMap, hd2g, hf_eq]
    ring
  · rintro ⟨z, rfl⟩
    let u4 : Kˣ := Units.mk0 4 h4
    refine ⟨-(z / 2), z / 2, u4, by simp, ?_⟩
    simp only [splitProd_cons, splitProd_nil, mul_one, u4, Units.val_mk0]
    have h2C : (2 : LinearDiffOp d) = constOp d 2 := (map_ofNat (constOp d) 2).symm
    have h4eq : constOp d (4 : K) = constOp d (2 : K) * constOp d (2 : K) := by
      rw [← map_mul]; norm_num
    have hcomm2 : constOp d (2 : K) * (derivOp d - constOp d (-(z / 2))) =
        (2 * derivOp d + constOp d z) := by
      rw [mul_sub, h2C, ← map_mul]
      have hz : (2 : K) * -(z / 2) = -z := by field_simp [h2]
      rw [hz, map_neg, sub_neg_eq_add]
    have hcomm2' : (derivOp d - constOp d (-(z / 2))) * constOp d (2 : K) =
        constOp d (2 : K) * (derivOp d - constOp d (-(z / 2))) := by
      have hd2 : d (2 : K) = 0 := d.map_ofNat 2
      rw [sub_mul, derivOp_mul_constOp, hd2, map_zero, add_zero, mul_sub, ← map_mul, ← map_mul,
        mul_comm _ (2 : K)]
    have hr2 : constOp d (2 : K) * (derivOp d - constOp d (z / 2)) =
        2 * derivOp d - constOp d z := by
      rw [mul_sub, h2C, ← map_mul]
      have hz : (2 : K) * (z / 2) = z := by field_simp [h2]
      rw [hz]
    calc
      4 * derivOp d ^ 2 + constOp d (omegaMap d z) =
          (2 * derivOp d + constOp d z) * (2 * derivOp d - constOp d z) :=
        (two_derivOp_add_mul_sub d z).symm
      _ = (constOp d 2 * (derivOp d - constOp d (-(z / 2)))) *
          (constOp d 2 * (derivOp d - constOp d (z / 2))) := by rw [hcomm2, hr2]
      _ = constOp d 2 * ((derivOp d - constOp d (-(z / 2))) * constOp d 2) *
          (derivOp d - constOp d (z / 2)) := by simp [mul_assoc]
      _ = constOp d 4 * ((derivOp d - constOp d (-(z / 2))) *
          (derivOp d - constOp d (z / 2))) := by
        rw [hcomm2', ← mul_assoc, ← h4eq, mul_assoc]

/-- Canonical derivation $d_{\mathrm{i}}(x + y\mathrm{i}) = d(x) + d(y)\mathrm{i}$ on the quadratic
extension $R[\mathrm{i}] := \mathrm{QuadraticAlgebra}\,R\,(-1)\,0$. -/
def quadImagDeriv (d : Derivation ℤ R R) :
    Derivation ℤ (QuadraticAlgebra R (-1) 0) (QuadraticAlgebra R (-1) 0) where
  toFun z := ⟨d z.re, d z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' n z := by ext <;> simp
  map_one_eq_zero' := by ext <;> simp
  leibniz' z w := by ext <;> simp [Derivation.leibniz] <;> ring

@[simp] theorem quadImagDeriv_mk (d : Derivation ℤ R R) (a b : R) :
    quadImagDeriv d ⟨a, b⟩ = ⟨d a, d b⟩ := by rfl

@[simp] theorem re_quadImagDeriv (d : Derivation ℤ R R) (z : QuadraticAlgebra R (-1) 0) :
    (quadImagDeriv d z).re = d z.re := by rfl

@[simp] theorem im_quadImagDeriv (d : Derivation ℤ R R) (z : QuadraticAlgebra R (-1) 0) :
    (quadImagDeriv d z).im = d z.im := by rfl

@[simp] theorem quadImagDeriv_omega (d : Derivation ℤ R R) :
    quadImagDeriv d QuadraticAlgebra.omega = 0 := by
  ext <;> simp [QuadraticAlgebra.omega]

/-- Quadratic conjugation `star` commutes with `quadImagDeriv`. -/
@[simp] theorem star_quadImagDeriv (d : Derivation ℤ R R)
    (z : QuadraticAlgebra R (-1) 0) :
    star (quadImagDeriv d z) = quadImagDeriv d (star z) := by
  ext <;> simp

/-- Binary Wronskian $\mathrm{wr}_d(a, b) := a\, d(b) - d(a)\, b$ of $a, b \in R$. -/
def wronskian (d : Derivation k R R) (a b : R) : R :=
  a * d b - d a * b

theorem wronskian_def (d : Derivation k R R) (a b : R) :
    wronskian d a b = a * d b - d a * b := by rfl

/-- For any unit $w = a + b\mathrm{i} \in R[\mathrm{i}]^\times$ on the unit circle $a^2 + b^2 = 1$
when $2$ is invertible in $R$, the logarithmic derivative of $w$ is purely imaginary and equal to
$\mathrm{wr}_d(a, b)\, \mathrm{i}$. -/
theorem unitLogDeriv_quadImag_of_norm_eq_one (d : Derivation ℤ R R)
    (w : (QuadraticAlgebra R (-1) 0)ˣ) (h2 : IsUnit (2 : R))
    (hnorm : (w : QuadraticAlgebra R (-1) 0).re ^ 2 +
      (w : QuadraticAlgebra R (-1) 0).im ^ 2 = 1) :
    unitLogDeriv (quadImagDeriv d) w =
      ⟨0, wronskian d (w : QuadraticAlgebra R (-1) 0).re
        (w : QuadraticAlgebra R (-1) 0).im⟩ := by
  let a := (w : QuadraticAlgebra R (-1) 0).re
  let b := (w : QuadraticAlgebra R (-1) 0).im
  have hw_eq : (w : QuadraticAlgebra R (-1) 0) = ⟨a, b⟩ := by ext <;> rfl
  have hconj_mul : (⟨a, -b⟩ : QuadraticAlgebra R (-1) 0) * (w : QuadraticAlgebra R (-1) 0) = 1 := by
    rw [hw_eq]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      linear_combination hnorm
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  have hinv : (↑w⁻¹ : QuadraticAlgebra R (-1) 0) = ⟨a, -b⟩ := by
    calc
      (↑w⁻¹ : QuadraticAlgebra R (-1) 0) =
          ((⟨a, -b⟩ : QuadraticAlgebra R (-1) 0) * (w : QuadraticAlgebra R (-1) 0)) *
            (↑w⁻¹ : QuadraticAlgebra R (-1) 0) := by rw [hconj_mul, one_mul]
      _ = ⟨a, -b⟩ := by rw [mul_assoc, Units.mul_inv, mul_one]
  have hdiff := congrArg d hnorm
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, d.map_one_eq_zero] at hdiff
  simp only [Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul] at hdiff
  have hadb : a * d a + b * d b = 0 := by
    rcases h2 with ⟨u2, hu2⟩
    have h2mul : (2 : R) * (a * d a + b * d b) = 0 := by linear_combination hdiff
    calc
      a * d a + b * d b = ((↑u2⁻¹ : R) * (u2 : R)) * (a * d a + b * d b) := by
        rw [Units.inv_mul, one_mul]
      _ = (↑u2⁻¹ : R) * ((2 : R) * (a * d a + b * d b)) := by rw [hu2]; ring
      _ = 0 := by rw [h2mul, mul_zero]
  rw [unitLogDeriv, hinv, hw_eq, quadImagDeriv_mk]
  ext
  · simp only [QuadraticAlgebra.re_mul]
    linear_combination hadb
  · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]
    unfold wronskian
    ring

/-- Concrete non-vacuity benchmark over $\mathbb{Q}[T]$: under $\partial = \mathrm{d}/\mathrm{d}T$,
the operator $4 \partial^2 + C(\omega_\partial(T)) = 4 \partial^2 - C(2 + T^2)$ splits as
$4 (\partial + C(T/2))(\partial - C(T/2))$ and is nonzero. -/
theorem derivOp_sub_derivOp_eq_zero_rat_ne_zero :
    let d := Polynomial.derivative' (R := ℚ)
    let A : LinearDiffOp d := 4 * derivOp d ^ 2 + constOp d (omegaMap d Polynomial.X)
    A ≠ 0 ∧ ∃ g₁ g₂ : Polynomial ℚ, IsOperatorSplitting d A [g₁, g₂] := by
  intro d A
  have h2C : (2 : LinearDiffOp d) = constOp d (Polynomial.C 2) := by
    rw [map_ofNat Polynomial.C 2]
    exact (map_ofNat (constOp d) 2).symm
  have h4C : (4 : LinearDiffOp d) = constOp d (Polynomial.C 4) := by
    rw [map_ofNat Polynomial.C 4]
    exact (map_ofNat (constOp d) 4).symm
  refine ⟨?_, ?_⟩
  · intro h0
    have hc2 := congrArg (fun p ↦ TauCeti.OreExtension.coeff p 2) h0
    have hlhs : A = TauCeti.OreExtension.monomial 2 (Polynomial.C 4) +
        TauCeti.OreExtension.monomial 0 (omegaMap d Polynomial.X) := by
      dsimp only [A]
      rw [h4C, constOp_apply, constOp_apply, derivOp_def,
        TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.monomial_zero_left]
    rw [hlhs] at hc2
    simp only [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial,
      TauCeti.OreExtension.coeff_zero] at hc2
    have hc20 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hc2
    norm_num at hc20
  · refine ⟨-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)), Polynomial.X * Polynomial.C (2⁻¹ : ℚ),
      Units.map Polynomial.C.toMonoidHom (Units.mk0 (4 : ℚ) (by norm_num)), by simp, ?_⟩
    simp only [A, splitProd_cons, splitProd_nil, mul_one, Units.coe_map]
    change 4 * derivOp d ^ 2 + constOp d (omegaMap d Polynomial.X) =
      constOp d (Polynomial.C 4) *
        ((derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) *
          (derivOp d - constOp d (Polynomial.X * Polynomial.C (2⁻¹ : ℚ))))
    have h4eq : constOp d (Polynomial.C (4 : ℚ)) =
        constOp d (Polynomial.C (2 : ℚ)) * constOp d (Polynomial.C (2 : ℚ)) := by
      rw [← map_mul, ← map_mul]; norm_num
    have hcomm : (derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) *
        constOp d (Polynomial.C (2 : ℚ)) =
        constOp d (Polynomial.C (2 : ℚ)) *
          (derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) := by
      have hd2 : d (Polynomial.C (2 : ℚ)) = 0 := by simp [d]
      rw [sub_mul, derivOp_mul_constOp, hd2, map_zero, add_zero, mul_sub, ← map_mul, ← map_mul,
        mul_comm]
    have hx_pos : Polynomial.C (2 : ℚ) * (Polynomial.X * Polynomial.C (2⁻¹ : ℚ)) =
        Polynomial.X := by
      rw [mul_comm Polynomial.X, ← mul_assoc, ← map_mul]
      norm_num
    have hl : constOp d (Polynomial.C (2 : ℚ)) *
        (derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) =
        2 * derivOp d + constOp d Polynomial.X := by
      rw [mul_sub, h2C, ← map_mul, mul_neg, hx_pos, map_neg, sub_neg_eq_add]
    have hr : constOp d (Polynomial.C (2 : ℚ)) *
        (derivOp d - constOp d (Polynomial.X * Polynomial.C (2⁻¹ : ℚ))) =
        2 * derivOp d - constOp d Polynomial.X := by
      rw [mul_sub, h2C, ← map_mul, hx_pos]
    calc
      4 * derivOp d ^ 2 + constOp d (omegaMap d Polynomial.X) =
          (2 * derivOp d + constOp d Polynomial.X) *
            (2 * derivOp d - constOp d Polynomial.X) :=
        (two_derivOp_add_mul_sub d Polynomial.X).symm
      _ = (constOp d (Polynomial.C 2) *
            (derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ))))) *
          (constOp d (Polynomial.C 2) *
            (derivOp d - constOp d (Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) := by
        rw [hl, hr]
      _ = constOp d (Polynomial.C 2) *
            ((derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) *
              constOp d (Polynomial.C 2)) *
            (derivOp d - constOp d (Polynomial.X * Polynomial.C (2⁻¹ : ℚ))) := by
        simp [mul_assoc]
      _ = constOp d (Polynomial.C 4) *
          ((derivOp d - constOp d (-(Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) *
            (derivOp d - constOp d (Polynomial.X * Polynomial.C (2⁻¹ : ℚ)))) := by
        rw [hcomm, ← mul_assoc, ← h4eq, mul_assoc]

end SplittingsAndQuadratic

end DifferentialOperator
