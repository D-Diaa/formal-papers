module

public import PaperLib.RingTheory.Derivation.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Univariate Differential Polynomials, Conjugations, Complexity, and Separants

This module develops the structural calculus of univariate differential polynomial rings
$R\{Y\} = R[Y, Y', Y'', \dots]$ (realized on `MvPolynomial (Unit × ℕ) R`), including jet order,
multiplicity at zero, total degree, isobaric jet weight, homogeneous decompositions, additive,
multiplicative, and compositional conjugations ($P_{+a}$, $P_{\times a}$, $P^\phi$), Ritt--Kolchin
complexity triples $\mathrm{c}(P) \in \mathbb{N}^3$, and the separant
$S_P = \partial P / \partial Y^{(r)}$ together with its exact transformation laws:

- **Jet invariants and homogeneous parts**: `jetVar`, `diffIndet`, `jetOrder`, `mulAtZero`,
  `degWithBot`, `natJetWeight`, `jetWeight`, `homogPart`, `superlinearPart`.
- **Additive, multiplicative, and compositional conjugations**: `addConj`, `mulConj`, `compConj`,
  `compConjAlgEquiv`, evaluation laws $P_{+a}(y) = P(a + y)$, $P_{\times a}(y) = P(a y)$, and
  $P^\phi(y) = P(y)$, monoid/group functoriality, and homogeneity preservation.
- **Complexity and separant**: `jetComplexity`, `JetComplexityLT`, `separant`, invariance of
  complexity under all three conjugations, strict drop $\mathrm{c}(S_P) < \mathrm{c}(P)$ on
  non-constant differential polynomials, and the transformation identities
  $S_{P_{+a}} = (S_P)_{+a}$, $S_{P_{\times u}} = u \cdot (S_P)_{\times u}$, and
  $S_{P^\phi} = \phi^{\mathrm{order}(P)} (S_P)^\phi$.

## Main declarations

- `DifferentialJet.UnivariateDiffPoly`, `DifferentialJet.jetVar`, `DifferentialJet.diffIndet`,
  `DifferentialJet.diffPolyDeriv`, `DifferentialJet.evalDiffPoly`.
- `DifferentialJet.jetOrder`, `DifferentialJet.mulAtZero`, `DifferentialJet.degWithBot`,
  `DifferentialJet.natJetWeight`, `DifferentialJet.jetWeight`, `DifferentialJet.homogPart`,
  `DifferentialJet.superlinearPart`.
- `DifferentialJet.addConj`, `DifferentialJet.mulConj`, `DifferentialJet.mulConjAlgEquiv`,
  `DifferentialJet.compConj`, `DifferentialJet.compConjAlgEquiv`.
- `DifferentialJet.jetComplexity`, `DifferentialJet.JetComplexityLT`, `DifferentialJet.separant`,
  `DifferentialJet.separant_addConj`, `DifferentialJet.separant_mulConj_unit`,
  `DifferentialJet.separant_compConj`, and the concrete nonvanishing check
  `DifferentialJet.separant_quadJet_rat_ne_zero`.
-/

public section

namespace DifferentialJet

open MvPolynomial

/-! ### 1. Univariate differential polynomial carrier, jet order, multiplicity, degree, weight -/

section Invariants

/-- Univariate differential polynomial ring $R\{Y\} = R[Y, Y', Y'', \dots]$ over $R$, realized on
the canonical multivariable polynomial carrier `MvPolynomial (Unit × ℕ) R`. -/
abbrev UnivariateDiffPoly (R : Type*) [CommSemiring R] : Type _ :=
  MvPolynomial (Unit × ℕ) R

/-- The $n$-th formal derivative variable $Y^{(n)} = X_{((), n)}$ in $R\{Y\}$. -/
noncomputable def jetVar (R : Type*) [CommSemiring R] (n : ℕ) : UnivariateDiffPoly R :=
  MvPolynomial.X ((), n)

theorem jetVar_def (R : Type*) [CommSemiring R] (n : ℕ) :
    jetVar R n = MvPolynomial.X ((), n) := by rfl

/-- The primary differential indeterminate $Y = Y^{(0)}$ in $R\{Y\}$. -/
noncomputable def diffIndet (R : Type*) [CommSemiring R] : UnivariateDiffPoly R :=
  MvPolynomial.differentialX R ()

@[simp] theorem diffIndet_eq_jetVar_zero (R : Type*) [CommSemiring R] :
    diffIndet R = jetVar R 0 := by rfl

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Canonical differential-polynomial $k$-derivation on $R\{Y\}$ extending $d : R \to R$. -/
noncomputable def diffPolyDeriv (d : Derivation k R R) :
    Derivation k (UnivariateDiffPoly R) (UnivariateDiffPoly R) :=
  MvPolynomial.differentialPolyDeriv Unit d

theorem diffPolyDeriv_def (d : Derivation k R R) :
    diffPolyDeriv d = MvPolynomial.differentialPolyDeriv Unit d := by rfl

@[simp] theorem diffPolyDeriv_C (d : Derivation k R R) (r : R) :
    diffPolyDeriv d (C r) = C (d r) := by exact MvPolynomial.differentialPolyDeriv_C Unit d r

@[simp] theorem diffPolyDeriv_jetVar (d : Derivation k R R) (n : ℕ) :
    diffPolyDeriv d (jetVar R n) = jetVar R (n + 1) := by
  exact MvPolynomial.differentialPolyDeriv_X Unit d ((), n)

@[simp] theorem diffPolyDeriv_X (d : Derivation k R R) (p : Unit × ℕ) :
    diffPolyDeriv d (X p) = X (p.1, p.2 + 1) := by
  exact MvPolynomial.differentialPolyDeriv_X Unit d p

/-- Univariate differential evaluation $\mathrm{ev}_{f, \delta, y} : R\{Y\} \to+* S$ sending
$C(r) \mapsto f(r)$ and $Y^{(n)} \mapsto \delta^{[n]}(y)$. -/
noncomputable def evalDiffPoly (f : R →+* S) (δ : S → S) (y : S) :
    UnivariateDiffPoly R →+* S :=
  MvPolynomial.differentialEval₂Hom f δ (fun _ ↦ y)

theorem evalDiffPoly_def (f : R →+* S) (δ : S → S) (y : S) :
    evalDiffPoly f δ y = MvPolynomial.differentialEval₂Hom f δ (fun _ ↦ y) := by rfl

@[simp] theorem evalDiffPoly_C (f : R →+* S) (δ : S → S) (y : S) (r : R) :
    evalDiffPoly f δ y (C r) = f r := by
  exact MvPolynomial.differentialEval₂Hom_C f δ (fun _ ↦ y) r

@[simp] theorem evalDiffPoly_jetVar (f : R →+* S) (δ : S → S) (y : S) (n : ℕ) :
    evalDiffPoly f δ y (jetVar R n) = δ^[n] y := by
  exact MvPolynomial.differentialEval₂Hom_X f δ (fun _ ↦ y) ((), n)

@[simp] theorem evalDiffPoly_X (f : R →+* S) (δ : S → S) (y : S) (p : Unit × ℕ) :
    evalDiffPoly f δ y (X p) = δ^[p.2] y := by
  exact MvPolynomial.differentialEval₂Hom_X f δ (fun _ ↦ y) p

/-- Intertwining of `evalDiffPoly` with `diffPolyDeriv`. -/
theorem evalDiffPoly_diffPolyDeriv {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (y : S) (P : UnivariateDiffPoly R) :
    evalDiffPoly f δ y (diffPolyDeriv d P) = δ (evalDiffPoly f δ y P) := by
  exact MvPolynomial.differentialEval₂Hom_differentialPolyDeriv hf (fun _ ↦ y) P

/-- The differential order $\mathrm{order}(P) \in \mathbb{N}$ of $P \in R\{Y\}$, defined as the
supremum of the jet indices occurring in the monomial support of $P$ (and $0$ when $P \in R$). -/
noncomputable def jetOrder (P : UnivariateDiffPoly R) : ℕ :=
  P.support.sup fun s ↦ s.support.sup Prod.snd

theorem jetOrder_def (P : UnivariateDiffPoly R) :
    jetOrder P = P.support.sup fun s ↦ s.support.sup Prod.snd := by rfl

/-- Every jet variable `((), m)` in the support of a monomial `s ∈ P.support` satisfies
`m ≤ jetOrder P`. -/
theorem snd_le_jetOrder_of_mem_support {P : UnivariateDiffPoly R} {s : (Unit × ℕ) →₀ ℕ}
    {p : Unit × ℕ} (hs : s ∈ P.support) (hp : p ∈ s.support) :
    p.2 ≤ jetOrder P := by
  exact le_trans (Finset.le_sup (f := Prod.snd) hp)
    (Finset.le_sup (f := fun t : (Unit × ℕ) →₀ ℕ ↦ t.support.sup Prod.snd) hs)

/-- For any $m > \mathrm{order}(P)$, `P.degreeOf ((), m) = 0`. -/
theorem degreeOf_eq_zero_of_jetOrder_lt {P : UnivariateDiffPoly R} {m : ℕ}
    (hm : jetOrder P < m) : P.degreeOf ((), m) = 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_eq_zero]
  intro s hs
  by_contra hne
  exact hm.not_ge (snd_le_jetOrder_of_mem_support hs (Finsupp.mem_support_iff.mpr hne))

/-- Partial derivative with respect to $Y^{(m)}$ vanishes whenever $m > \mathrm{order}(P)$. -/
theorem pderiv_eq_zero_of_jetOrder_lt {P : UnivariateDiffPoly R} {m : ℕ}
    (hm : jetOrder P < m) : MvPolynomial.pderiv ((), m) P = 0 := by
  ext s
  rw [MvPolynomial.coeff_pderiv]
  change P.coeff (s + Finsupp.single ((), m) 1) * _ = 0
  by_cases h0 : P.coeff (s + Finsupp.single ((), m) 1) = 0
  · rw [h0, zero_mul]
  · exfalso
    have hs : s + Finsupp.single ((), m) 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr h0
    have hp : ((), m) ∈ (s + Finsupp.single ((), m) 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    exact hm.not_ge (snd_le_jetOrder_of_mem_support hs hp)

/-- `jetOrder P ≤ r` iff every jet index $m > r$ has `degreeOf ((), m) P = 0`. -/
theorem jetOrder_le_iff {P : UnivariateDiffPoly R} {r : ℕ} :
    jetOrder P ≤ r ↔ ∀ m > r, P.degreeOf ((), m) = 0 := by
  classical
  refine ⟨fun hr m hm ↦ degreeOf_eq_zero_of_jetOrder_lt (lt_of_le_of_lt hr hm), fun h ↦ ?_⟩
  simp only [jetOrder, Finset.sup_le_iff]
  intro s hs ⟨⟨⟩, m⟩ hsm
  by_contra hnot
  have hm : m > r := Nat.lt_of_not_ge hnot
  have hdeg : 0 < P.degreeOf ((), m) := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsm))
      (Finset.le_sup (f := fun t : (Unit × ℕ) →₀ ℕ ↦ t ((), m)) hs)
  rw [h m hm] at hdeg
  exact lt_irrefl 0 hdeg

@[simp] theorem jetOrder_C (r : R) : jetOrder (C r : UnivariateDiffPoly R) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (jetOrder_le_iff.mpr fun m _ ↦ MvPolynomial.degreeOf_C _ _)

@[simp] theorem jetOrder_zero : jetOrder (0 : UnivariateDiffPoly R) = 0 := by
  simpa using jetOrder_C (0 : R)

@[simp] theorem jetOrder_one : jetOrder (1 : UnivariateDiffPoly R) = 0 := by
  simpa using jetOrder_C (1 : R)

@[simp] theorem jetOrder_jetVar [Nontrivial R] (n : ℕ) : jetOrder (jetVar R n) = n := by
  classical
  apply le_antisymm
  · rw [jetOrder_le_iff]; intro m hm; rw [jetVar_def, MvPolynomial.degreeOf_X]; simp [hm.ne']
  · by_contra hlt; push Not at hlt
    have h0 := degreeOf_eq_zero_of_jetOrder_lt hlt
    rw [jetVar_def, MvPolynomial.degreeOf_X] at h0; simp at h0

/-- Order of a sum is at most the maximum of the orders. -/
theorem jetOrder_add_le (P Q : UnivariateDiffPoly R) :
    jetOrder (P + Q) ≤ max (jetOrder P) (jetOrder Q) := by
  classical
  rw [jetOrder_le_iff]
  intro m hm
  have hmP : jetOrder P < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmQ : jetOrder Q < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hle := MvPolynomial.degreeOf_add_le ((), m) P Q
  rw [degreeOf_eq_zero_of_jetOrder_lt hmP, degreeOf_eq_zero_of_jetOrder_lt hmQ, max_self] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Order of a product is at most the maximum of the orders. -/
theorem jetOrder_mul_le (P Q : UnivariateDiffPoly R) :
    jetOrder (P * Q) ≤ max (jetOrder P) (jetOrder Q) := by
  classical
  rw [jetOrder_le_iff]
  intro m hm
  have hmP : jetOrder P < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmQ : jetOrder Q < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hle := MvPolynomial.degreeOf_mul_le ((), m) P Q
  rw [degreeOf_eq_zero_of_jetOrder_lt hmP, degreeOf_eq_zero_of_jetOrder_lt hmQ, add_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Order of a power is bounded by the order of the base. -/
theorem jetOrder_pow_le (P : UnivariateDiffPoly R) (n : ℕ) :
    jetOrder (P ^ n) ≤ jetOrder P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact le_trans (jetOrder_mul_le _ _) (max_le ih le_rfl)

/-- Order of a finite sum is bounded by any uniform bound on its summands. -/
theorem jetOrder_sum_le {ι : Type*} (s : Finset ι) (f : ι → UnivariateDiffPoly R) {r : ℕ}
    (hf : ∀ i ∈ s, jetOrder (f i) ≤ r) : jetOrder (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (jetOrder_add_le _ _) (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Order of a finite product is bounded by any uniform bound on its factors. -/
theorem jetOrder_prod_le {ι : Type*} (s : Finset ι) (f : ι → UnivariateDiffPoly R) {r : ℕ}
    (hf : ∀ i ∈ s, jetOrder (f i) ≤ r) : jetOrder (∏ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact le_trans (jetOrder_mul_le _ _) (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Whenever `jetOrder P > 0`, `P` genuinely involves `Y^{(jetOrder P)}`. -/
theorem degreeOf_jetOrder_pos_of_pos {P : UnivariateDiffPoly R} (hpos : 0 < jetOrder P) :
    0 < P.degreeOf ((), jetOrder P) := by
  classical
  by_contra h0
  push Not at h0
  have hle : jetOrder P ≤ jetOrder P - 1 := by
    rw [jetOrder_le_iff]
    intro m hm
    rcases lt_trichotomy m (jetOrder P) with hlt | rfl | hgt
    · omega
    · exact Nat.eq_zero_of_le_zero h0
    · exact degreeOf_eq_zero_of_jetOrder_lt hgt
  omega

/-- Multiplicity $\mathrm{mul}(P) \in \mathbb{N} \cup \{\top\}$ of $P \in R\{Y\}$ at $0$, equal to
$\top$ when $P = 0$ and $\min\{|s| : P_s \ne 0\}$ when $P \ne 0$. -/
noncomputable def mulAtZero (P : UnivariateDiffPoly R) : WithTop ℕ :=
  P.support.inf fun s ↦ ((s.sum fun _ e ↦ e : ℕ) : WithTop ℕ)

theorem mulAtZero_def (P : UnivariateDiffPoly R) :
    mulAtZero P = P.support.inf fun s ↦ ((s.sum fun _ e ↦ e : ℕ) : WithTop ℕ) := by rfl

@[simp] theorem mulAtZero_zero : mulAtZero (0 : UnivariateDiffPoly R) = ⊤ := by simp [mulAtZero]

@[simp] theorem mulAtZero_eq_top_iff {P : UnivariateDiffPoly R} :
    mulAtZero P = ⊤ ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mulAtZero_zero⟩
  rw [mulAtZero_def, Finset.inf_eq_top_iff] at h
  ext s; change P.coeff s = 0; by_contra hs
  exact WithTop.coe_ne_top (h s (MvPolynomial.mem_support_iff.mpr hs))

/-- Extended total degree $\mathrm{deg}(P) \in \mathbb{N} \cup \{\bot\}$ of $P \in R\{Y\}$, equal
to $\bot$ when $P = 0$ and `(P.totalDegree : WithBot ℕ)` when $P \ne 0$. -/
noncomputable def degWithBot (P : UnivariateDiffPoly R) : WithBot ℕ :=
  by classical exact if P = 0 then ⊥ else (P.totalDegree : WithBot ℕ)

theorem degWithBot_def (P : UnivariateDiffPoly R) :
    degWithBot P = (by classical exact if P = 0 then ⊥ else (P.totalDegree : WithBot ℕ)) := by rfl

@[simp] theorem degWithBot_zero : degWithBot (0 : UnivariateDiffPoly R) = ⊥ := by
  classical simp [degWithBot]

theorem degWithBot_of_ne_zero {P : UnivariateDiffPoly R} (hP : P ≠ 0) :
    degWithBot P = (P.totalDegree : WithBot ℕ) := by classical simp [degWithBot, hP]

/-- Isobaric natural weight $\mathrm{wt}_{\mathbb{N}}(P) =
\max_{s \in \mathrm{supp}(P)} \sum_k k s_k$ of $P \in R\{Y\}$. -/
noncomputable def natJetWeight (P : UnivariateDiffPoly R) : ℕ :=
  P.weightedTotalDegree Prod.snd

theorem natJetWeight_def (P : UnivariateDiffPoly R) :
    natJetWeight P = P.weightedTotalDegree Prod.snd := by rfl

/-- Extended isobaric weight $\mathrm{wt}(P) \in \mathbb{N} \cup \{\bot\}$, equal to $\bot$ when
$P = 0$ and `(natJetWeight P : WithBot ℕ)` when $P \ne 0$. -/
noncomputable def jetWeight (P : UnivariateDiffPoly R) : WithBot ℕ :=
  by classical exact if P = 0 then ⊥ else (natJetWeight P : WithBot ℕ)

theorem jetWeight_def (P : UnivariateDiffPoly R) :
    jetWeight P = (by classical exact if P = 0 then ⊥ else (natJetWeight P : WithBot ℕ)) := by rfl

@[simp] theorem jetWeight_zero : jetWeight (0 : UnivariateDiffPoly R) = ⊥ := by
  classical simp [jetWeight]

/-- Homogeneous part $P_d$ of total degree $d \in \mathbb{N}$ of $P \in R\{Y\}$. -/
noncomputable def homogPart (d : ℕ) : UnivariateDiffPoly R →ₗ[R] UnivariateDiffPoly R :=
  MvPolynomial.homogeneousComponent d

theorem homogPart_def (d : ℕ) :
    homogPart (R := R) d = MvPolynomial.homogeneousComponent d := by rfl

@[simp] theorem homogPart_zero (P : UnivariateDiffPoly R) :
    homogPart 0 P = C (constantCoeff P) := by
  rw [homogPart_def, MvPolynomial.homogeneousComponent_zero, MvPolynomial.constantCoeff_eq]

/-- Superlinear part $P_{>1} := P - P_0 - P_1$ of $P \in R\{Y\}$. -/
noncomputable def superlinearPart (P : UnivariateDiffPoly R) : UnivariateDiffPoly R :=
  P - homogPart 0 P - homogPart 1 P

/-- Decomposition $P = P_0 + P_1 + P_{>1}$ into constant, linear, and superlinear parts. -/
theorem eq_homogPart_zero_add_one_add_superlinearPart (P : UnivariateDiffPoly R) :
    homogPart 0 P + homogPart 1 P + superlinearPart P = P := by
  unfold superlinearPart
  ring

end Invariants

/-! ### 2. Triangular jet substitutions -/

section TriangularSubstitution

variable {R : Type*} [CommRing R]

private lemma jetOrder_aeval_le {g : Unit × ℕ → UnivariateDiffPoly R}
    (hg : ∀ n : ℕ, jetOrder (g ((), n)) ≤ n) (P : UnivariateDiffPoly R) :
    jetOrder (MvPolynomial.aeval g P) ≤ jetOrder P := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine jetOrder_sum_le P.support _ fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, ← MvPolynomial.C_eq_algebraMap]
  refine le_trans (jetOrder_mul_le _ _) (max_le (by simp) ?_)
  rw [Finsupp.prod]
  refine jetOrder_prod_le s.support _ fun p hp ↦ ?_
  have hp_eq : p = ((), p.2) := rfl
  rw [hp_eq]
  exact le_trans (jetOrder_pow_le _ _)
    (le_trans (hg p.2) (snd_le_jetOrder_of_mem_support hs hp))

private lemma degreeOf_aeval_le_of_triangular {g : Unit × ℕ → UnivariateDiffPoly R} (r : ℕ)
    (hlow : ∀ m < r, (g ((), m)).degreeOf ((), r) = 0)
    (htop : (g ((), r)).degreeOf ((), r) ≤ 1)
    {P : UnivariateDiffPoly R} (hP : jetOrder P ≤ r) :
    (MvPolynomial.aeval g P).degreeOf ((), r) ≤ P.degreeOf ((), r) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  have hsum_deg : ∀ (t : Finset ((Unit × ℕ) →₀ ℕ))
      (f : ((Unit × ℕ) →₀ ℕ) → UnivariateDiffPoly R) (B : ℕ),
      (∀ s ∈ t, (f s).degreeOf ((), r) ≤ B) → (∑ s ∈ t, f s).degreeOf ((), r) ≤ B := by
    intro t f B hf
    induction t using Finset.induction with
    | empty => simp
    | insert s t hs ih =>
      rw [Finset.sum_insert hs]
      exact le_trans (MvPolynomial.degreeOf_add_le _ _ _)
        (max_le (hf s (Finset.mem_insert_self s t))
          (ih fun s' hs' ↦ hf s' (Finset.mem_insert_of_mem hs')))
  refine hsum_deg P.support _ (P.degreeOf ((), r)) fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, ← MvPolynomial.C_eq_algebraMap]
  refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  rw [MvPolynomial.degreeOf_C, zero_add, Finsupp.prod]
  have hprod_deg : ∀ (u : Finset (Unit × ℕ)), (∀ p ∈ u, p ∈ s.support) →
      (∏ p ∈ u, g p ^ s p).degreeOf ((), r) ≤ ∑ p ∈ u, if p = ((), r) then s p else 0 := by
    intro u hu
    induction u using Finset.induction with
    | empty => simp
    | insert p u hp ih =>
      rw [Finset.prod_insert hp, Finset.sum_insert hp]
      refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have ih' := ih fun q hq ↦ hu q (Finset.mem_insert_of_mem hq)
      have hp_eq : p = ((), p.2) := rfl
      have hm_le : p.2 ≤ r :=
        le_trans (snd_le_jetOrder_of_mem_support hs (hu _ (Finset.mem_insert_self _ _))) hP
      rcases lt_or_eq_of_le hm_le with hlt | hm_eq
      · have h0 : (g p ^ s p).degreeOf ((), r) = 0 := by
          rw [hp_eq]
          have hpow := MvPolynomial.degreeOf_pow_le ((), r) (g ((), p.2)) (s ((), p.2))
          rw [hlow p.2 hlt, mul_zero] at hpow
          exact Nat.eq_zero_of_le_zero hpow
        have hne : p ≠ ((), r) := by rw [hp_eq]; simp [hlt.ne]
        simp only [h0, hne, ↓reduceIte, zero_add]
        exact ih'
      · have hp_r : p = ((), r) := by rw [hp_eq, hm_eq]
        rw [hp_r]
        simp only [↓reduceIte]
        have hpow := MvPolynomial.degreeOf_pow_le ((), r) (g ((), r)) (s ((), r))
        have h1 : s ((), r) * (g ((), r)).degreeOf ((), r) ≤ s ((), r) * 1 :=
          Nat.mul_le_mul_left _ htop
        omega
  refine le_trans (hprod_deg s.support fun _ h ↦ h) ?_
  have hsum_ite : (∑ p ∈ s.support, if p = ((), r) then s p else 0) ≤ s ((), r) := by
    by_cases hr : ((), r) ∈ s.support
    · rw [Finset.sum_eq_single ((), r)]
      · simp
      · intro b _ hne; simp [hne]
      · intro habs; exact absurd hr habs
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro b hb
        have hne : b ≠ ((), r) := fun heq ↦ hr (heq ▸ hb)
        simp [hne]
  refine le_trans hsum_ite ?_
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun t : (Unit × ℕ) →₀ ℕ ↦ t ((), r)) hs

private lemma pderiv_aeval_eq_sum_range (g : Unit × ℕ → UnivariateDiffPoly R) (q : Unit × ℕ)
    {N : ℕ} {P : UnivariateDiffPoly R} (hP : jetOrder P ≤ N) :
    MvPolynomial.pderiv q (MvPolynomial.aeval g P) =
      ∑ m ∈ Finset.range (N + 1),
        MvPolynomial.aeval g (MvPolynomial.pderiv ((), m) P) *
          MvPolynomial.pderiv q (g ((), m)) := by
  have hext : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ (Q : UnivariateDiffPoly R), jetOrder Q ≤ M₁ →
      (∑ m ∈ Finset.range (M₁ + 1),
        MvPolynomial.aeval g (MvPolynomial.pderiv ((), m) Q) *
          MvPolynomial.pderiv q (g ((), m))) =
      ∑ m ∈ Finset.range (M₂ + 1),
        MvPolynomial.aeval g (MvPolynomial.pderiv ((), m) Q) *
          MvPolynomial.pderiv q (g ((), m)) := by
    intro M₁ M₂ h12 Q hQM₁
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm₁ ↦ ?_
    rw [Finset.mem_range, not_lt] at hm₁
    have hlt : jetOrder Q < m := lt_of_le_of_lt hQM₁ (by omega)
    rw [pderiv_eq_zero_of_jetOrder_lt hlt, map_zero, zero_mul]
  induction P using MvPolynomial.induction_on generalizing N with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ =>
    let M := max N (max (jetOrder P₁) (jetOrder P₂))
    have h1 : jetOrder P₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : jetOrder P₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [map_add, map_add, ih₁ h1, ih₂ h2,
      hext (le_max_left N (max (jetOrder P₁) (jetOrder P₂))) (P₁ + P₂) hP,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_add, map_add, add_mul]
  | mul_X P p₀ ih =>
    rcases p₀ with ⟨⟨⟩, m₀⟩
    let M := max N (max (jetOrder P) m₀)
    have hPM : jetOrder P ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm₀M : m₀ < M + 1 := by
      have : m₀ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.aeval_X, ih hPM,
      hext (le_max_left N (max (jetOrder P) m₀)) (P * X ((), m₀)) hP]
    have hsplit : ∑ m ∈ Finset.range (M + 1),
        MvPolynomial.aeval g (MvPolynomial.pderiv ((), m) (P * X ((), m₀))) *
          MvPolynomial.pderiv q (g ((), m)) =
        ∑ m ∈ Finset.range (M + 1),
          ((if m = m₀ then MvPolynomial.aeval g P * MvPolynomial.pderiv q (g ((), m₀)) else 0) +
            g ((), m₀) * (MvPolynomial.aeval g (MvPolynomial.pderiv ((), m) P) *
              MvPolynomial.pderiv q (g ((), m)))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hm : m = m₀
      · subst hm
        simp only [↓reduceIte, mul_one, map_add, map_mul, MvPolynomial.aeval_X]
        ring
      · have hne : (((), m₀) : Unit × ℕ) ≠ ((), m) := by simp [Ne.symm hm]
        simp only [hm, hne, ↓reduceIte, mul_zero, zero_add, map_mul, MvPolynomial.aeval_X]
        ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hite : (∑ m ∈ Finset.range (M + 1),
        if m = m₀ then MvPolynomial.aeval g P * MvPolynomial.pderiv q (g ((), m₀)) else 0) =
        MvPolynomial.aeval g P * MvPolynomial.pderiv q (g ((), m₀)) := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hne; simp [hne]
      · intro habs; exact absurd (Finset.mem_range.mpr hm₀M) habs
    rw [hite]

private lemma pderiv_top_aeval_of_triangular {g : Unit × ℕ → UnivariateDiffPoly R}
    (hg : ∀ n : ℕ, jetOrder (g ((), n)) ≤ n) {c : ℕ → R}
    (hc : ∀ n : ℕ, MvPolynomial.pderiv ((), n) (g ((), n)) = C (c n))
    (P : UnivariateDiffPoly R) :
    MvPolynomial.pderiv ((), jetOrder P) (MvPolynomial.aeval g P) =
      C (c (jetOrder P)) * MvPolynomial.aeval g (MvPolynomial.pderiv ((), jetOrder P) P) := by
  rw [pderiv_aeval_eq_sum_range g ((), jetOrder P) le_rfl, Finset.sum_eq_single (jetOrder P)]
  · rw [hc, mul_comm]
  · intro m hm hne
    rw [Finset.mem_range] at hm
    rw [pderiv_eq_zero_of_jetOrder_lt (lt_of_le_of_lt (hg m) (by omega)), mul_zero]
  · intro habs
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) habs

end TriangularSubstitution

/-! ### 3. Additive, multiplicative, and compositional conjugations -/

section Conjugations

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Additive conjugate $P_{+a}(Y) := P(a + Y)$ of $P \in R\{Y\}$ by $a \in R$ with respect to
$d : R \to R$, shifting each jet indeterminate $Y^{(n)} \mapsto Y^{(n)} + C(d^{[n]}(a))$. -/
noncomputable def addConj (d : Derivation k R R) (a : R) :
    UnivariateDiffPoly R →ₐ[R] UnivariateDiffPoly R :=
  MvPolynomial.taylor fun p : Unit × ℕ ↦ (⇑d)^[p.2] a

theorem addConj_def (d : Derivation k R R) (a : R) :
    addConj d a = MvPolynomial.taylor fun p : Unit × ℕ ↦ (⇑d)^[p.2] a := by rfl

theorem addConj_C (d : Derivation k R R) (a r : R) :
    addConj d a (C r) = C r := by exact MvPolynomial.taylor_C _ r

@[simp] theorem addConj_jetVar (d : Derivation k R R) (a : R) (n : ℕ) :
    addConj d a (jetVar R n) = jetVar R n + C ((⇑d)^[n] a) := by
  exact MvPolynomial.taylor_X _ ((), n)

@[simp] theorem addConj_zero (d : Derivation k R R) (P : UnivariateDiffPoly R) :
    addConj d 0 P = P := by
  have h0 : (fun p : Unit × ℕ ↦ (⇑d)^[p.2] (0 : R)) = 0 := by
    ext ⟨⟨⟩, n⟩; induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih]
  rw [addConj_def, h0, MvPolynomial.taylor_zero]

/-- Iterated additive conjugation satisfies $(P_{+a})_{+b} = P_{+(a + b)}$. -/
@[simp]
theorem addConj_addConj (d : Derivation k R R) (a b : R) (P : UnivariateDiffPoly R) :
    addConj d b (addConj d a P) = addConj d (a + b) P := by
  have hadd : (fun p : Unit × ℕ ↦ (⇑d)^[p.2] b) + (fun p : Unit × ℕ ↦ (⇑d)^[p.2] a) =
      fun p : Unit × ℕ ↦ (⇑d)^[p.2] (a + b) := by
    ext ⟨⟨⟩, n⟩
    simp only [Pi.add_apply]
    induction n with
    | zero => exact add_comm b a
    | succ n ih => simp [Function.iterate_succ_apply', ← ih, map_add]
  rw [addConj_def, addConj_def, addConj_def, MvPolynomial.taylor_taylor, hadd]

/-- Evaluation law for additive conjugation: $P_{+a}(y) = P(a + y)$ in any differential
extension. -/
@[simp]
theorem evalDiffPoly_addConj {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (a : R) (y : S) (P : UnivariateDiffPoly R) :
    evalDiffPoly f δ y (addConj d a P) = evalDiffPoly f δ (f a + y) P := by
  have hit : ∀ m : ℕ, (⇑δ)^[m] (f a + y) = f ((⇑d)^[m] a) + (⇑δ)^[m] y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => simp [Function.iterate_succ_apply', ihm, map_add, hf]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, map_mul, map_mul, ih, addConj_jetVar, map_add,
      evalDiffPoly_jetVar, evalDiffPoly_C, evalDiffPoly_jetVar, hit n]
    congr 1
    exact add_comm _ _

@[simp] theorem degreeOf_addConj (d : Derivation k R R) (a : R) (p : Unit × ℕ)
    (P : UnivariateDiffPoly R) :
    (addConj d a P).degreeOf p = P.degreeOf p := by exact MvPolynomial.degreeOf_taylor _ p P

@[simp] theorem totalDegree_addConj (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    (addConj d a P).totalDegree = P.totalDegree := by exact MvPolynomial.totalDegree_taylor _ P

@[simp] theorem jetOrder_addConj (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    jetOrder (addConj d a P) = jetOrder P := by
  apply le_antisymm
  · rw [jetOrder_le_iff]; intro m hm; rw [degreeOf_addConj]
    exact degreeOf_eq_zero_of_jetOrder_lt hm
  · rw [jetOrder_le_iff]; intro m hm; rw [← degreeOf_addConj d a]
    exact degreeOf_eq_zero_of_jetOrder_lt hm

/-- Multiplicative conjugate $P_{\times a}(Y) := P(a Y)$ of $P \in R\{Y\}$ by $a \in R$ with respect
to $d : R \to R$, substituting $Y^{(n)} \mapsto D_d^{[n]}(C(a) Y)$. -/
noncomputable def mulConj (d : Derivation k R R) (a : R) :
    UnivariateDiffPoly R →ₐ[R] UnivariateDiffPoly R :=
  MvPolynomial.aeval fun p : Unit × ℕ ↦ (⇑(diffPolyDeriv d))^[p.2] (C a * diffIndet R)

theorem mulConj_C (d : Derivation k R R) (a r : R) :
    mulConj d a (C r) = C r := by exact MvPolynomial.aeval_C _ r

@[simp] theorem mulConj_jetVar (d : Derivation k R R) (a : R) (n : ℕ) :
    mulConj d a (jetVar R n) = (⇑(diffPolyDeriv d))^[n] (C a * diffIndet R) := by
  exact MvPolynomial.aeval_X _ ((), n)

theorem mulConj_diffIndet (d : Derivation k R R) (a : R) :
    mulConj d a (diffIndet R) = C a * diffIndet R := by exact MvPolynomial.aeval_X _ ((), 0)

/-- Multiplicative conjugation commutes with `diffPolyDeriv`. -/
theorem mulConj_diffPolyDeriv (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    mulConj d a (diffPolyDeriv d P) = diffPolyDeriv d (mulConj d a P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [diffPolyDeriv_C, mulConj_C, mulConj_C, diffPolyDeriv_C]
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      diffPolyDeriv_jetVar, mulConj_jetVar, mulConj_jetVar, ih, Function.iterate_succ_apply',
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mulConj_jetVar]

/-- Multiplicative conjugation by $1$ is the identity. -/
@[simp]
theorem mulConj_one (d : Derivation k R R) (P : UnivariateDiffPoly R) :
    mulConj d 1 P = P := by
  have hjet : ∀ n : ℕ, (⇑(diffPolyDeriv d))^[n] (C (1 : R) * diffIndet R) = jetVar R n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, diffPolyDeriv_jetVar]
  induction P using MvPolynomial.induction_on with
  | C r => rw [mulConj_C]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, ih, mulConj_jetVar, hjet n]

/-- Iterated multiplicative conjugation satisfies $(P_{\times a})_{\times b} = P_{\times (a b)}$. -/
@[simp]
theorem mulConj_mulConj (d : Derivation k R R) (a b : R) (P : UnivariateDiffPoly R) :
    mulConj d b (mulConj d a P) = mulConj d (a * b) P := by
  have hjet : ∀ n : ℕ, mulConj d b (mulConj d a (jetVar R n)) = mulConj d (a * b) (jetVar R n) := by
    intro n
    induction n with
    | zero =>
      rw [← diffIndet_eq_jetVar_zero, mulConj_diffIndet, map_mul, mulConj_C, mulConj_diffIndet,
        mulConj_diffIndet, ← mul_assoc, ← map_mul]
    | succ n ih =>
      rw [← diffPolyDeriv_jetVar d n, mulConj_diffPolyDeriv, mulConj_diffPolyDeriv, ih,
        ← mulConj_diffPolyDeriv]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, map_mul, map_mul, ih, hjet n]

/-- Multiplicative conjugation by a unit $u \in R^\times$ as an $R$-algebra automorphism. -/
noncomputable def mulConjAlgEquiv (d : Derivation k R R) (u : Rˣ) :
    UnivariateDiffPoly R ≃ₐ[R] UnivariateDiffPoly R :=
  AlgEquiv.ofAlgHom (mulConj d (u : R)) (mulConj d (↑u⁻¹ : R))
    (AlgHom.ext fun P ↦ by simp [mulConj_mulConj])
    (AlgHom.ext fun P ↦ by simp [mulConj_mulConj])

/-- Evaluation law for multiplicative conjugation: $P_{\times a}(y) = P(a y)$. -/
@[simp]
theorem evalDiffPoly_mulConj {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (a : R) (y : S) (P : UnivariateDiffPoly R) :
    evalDiffPoly f δ y (mulConj d a P) = evalDiffPoly f δ (f a * y) P := by
  have hjet : ∀ n : ℕ, evalDiffPoly f δ y (mulConj d a (jetVar R n)) = (⇑δ)^[n] (f a * y) := by
    intro n
    induction n with
    | zero =>
      rw [← diffIndet_eq_jetVar_zero, mulConj_diffIndet, map_mul, evalDiffPoly_C,
        diffIndet_eq_jetVar_zero, evalDiffPoly_jetVar, Function.iterate_zero_apply,
        Function.iterate_zero_apply]
    | succ n ih =>
      rw [← diffPolyDeriv_jetVar d n, mulConj_diffPolyDeriv, evalDiffPoly_diffPolyDeriv hf, ih,
        Function.iterate_succ_apply']
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, map_mul, map_mul, ih, hjet n, evalDiffPoly_jetVar]

/-- Interaction between additive and multiplicative conjugation:
$(P_{+a b})_{\times b} = (P_{\times b})_{+a}$. -/
theorem mulConj_addConj (d : Derivation k R R) (a b : R) (P : UnivariateDiffPoly R) :
    mulConj d b (addConj d (a * b) P) = addConj d a (mulConj d b P) := by
  have htay : ∀ (c : R) (M : UnivariateDiffPoly R),
      addConj d c (diffPolyDeriv d M) = diffPolyDeriv d (addConj d c M) := by
    intro c M
    induction M using MvPolynomial.induction_on with
    | C r => simp
    | add M₁ M₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X M p ih =>
      rcases p with ⟨⟨⟩, n⟩
      rw [← jetVar_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        diffPolyDeriv_jetVar, addConj_jetVar, addConj_jetVar, ih, map_mul, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, addConj_jetVar, map_add, diffPolyDeriv_jetVar, diffPolyDeriv_C,
        Function.iterate_succ_apply']
  have hjet : ∀ n : ℕ, mulConj d b (addConj d (a * b) (jetVar R n)) =
      addConj d a (mulConj d b (jetVar R n)) := by
    intro n
    induction n with
    | zero =>
      rw [addConj_jetVar, map_add, mulConj_C, ← diffIndet_eq_jetVar_zero, mulConj_diffIndet,
        map_mul, addConj_C, diffIndet_eq_jetVar_zero, addConj_jetVar]
      simp only [Function.iterate_zero_apply]
      rw [mul_add, ← map_mul, mul_comm b a]
    | succ n ih =>
      rw [← diffPolyDeriv_jetVar d n, htay, mulConj_diffPolyDeriv, ih, ← htay,
        mulConj_diffPolyDeriv]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, map_mul, map_mul, map_mul, ih, hjet n]

private lemma isHomogeneous_one_diffPolyDeriv (d : Derivation k R R)
    {Q : UnivariateDiffPoly R} (hQ : Q.IsHomogeneous 1) :
    (diffPolyDeriv d Q).IsHomogeneous 1 := by
  have hmem : Q ∈ Submodule.span R (Set.range (X : Unit × ℕ → UnivariateDiffPoly R)) := by
    rwa [← MvPolynomial.homogeneousSubmodule_one_eq_span_X, MvPolynomial.mem_homogeneousSubmodule]
  clear hQ
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩
    rw [diffPolyDeriv_X]
    exact MvPolynomial.isHomogeneous_X R (p.1, p.2 + 1)
  | zero =>
    rw [map_zero]
    exact MvPolynomial.isHomogeneous_zero (Unit × ℕ) R 1
  | add x y _ _ hx hy =>
    rw [map_add]
    exact hx.add hy
  | smul r x hx ih =>
    have hx1 : x.IsHomogeneous 1 := by
      rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact hx
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, diffPolyDeriv_C, mul_comm x (C (d r))]
    exact (ih.C_mul r).add (hx1.C_mul (d r))

private lemma isHomogeneous_one_mulConj_jetVar (d : Derivation k R R) (a : R) (n : ℕ) :
    ((⇑(diffPolyDeriv d))^[n] (C a * diffIndet R)).IsHomogeneous 1 := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, diffIndet_eq_jetVar_zero, jetVar_def]
    exact MvPolynomial.isHomogeneous_C_mul_X a ((), 0)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isHomogeneous_one_diffPolyDeriv d ih

private lemma isHomogeneous_mulConj {d : Derivation k R R} {a : R} {m : ℕ}
    {P : UnivariateDiffPoly R} (hP : P.IsHomogeneous m) :
    (mulConj d a P).IsHomogeneous m := by
  unfold mulConj
  simpa only [one_mul] using
    hP.aeval _ fun p ↦ isHomogeneous_one_mulConj_jetVar d a p.2

/-- Multiplicative conjugation commutes with taking homogeneous components:
$(P_{\times a})_m = (P_m)_{\times a}$. -/
@[simp]
theorem homogPart_mulConj (d : Derivation k R R) (a : R) (m : ℕ) (P : UnivariateDiffPoly R) :
    homogPart m (mulConj d a P) = mulConj d a (homogPart m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  rw [Finset.sum_eq_single m]
  · rw [homogPart_def]
    exact MvPolynomial.homogeneousComponent_eq_self
      (isHomogeneous_mulConj (MvPolynomial.homogeneousComponent_isHomogeneous m P))
  · intro i _ him
    rw [homogPart_def, MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_mulConj (MvPolynomial.homogeneousComponent_isHomogeneous i P))]
    simp [him.symm]
  · intro hm
    rw [Finset.mem_range, not_lt] at hm
    have hlt : P.totalDegree < m := by omega
    rw [homogPart_def, MvPolynomial.homogeneousComponent_eq_zero m P hlt, map_zero, map_zero]

/-- Recursively defined compositional-conjugation jet polynomial $J_{d, \phi, n} \in R\{Y\}$
representing $Y^{(n)}$ in terms of the rescaled derivation $\delta = \phi^{-1} d$. -/
noncomputable def compConjJet (d : Derivation k R R) (φ : Rˣ) : ℕ → UnivariateDiffPoly R
  | 0 => jetVar R 0
  | n + 1 => C (φ : R) * diffPolyDeriv ((↑φ⁻¹ : R) • d) (compConjJet d φ n)

/-- Compositional conjugate $P^\phi \in R\{Y\}$ of $P \in R\{Y\}$ by a unit $\phi \in R^\times$. -/
noncomputable def compConj (d : Derivation k R R) (φ : Rˣ) :
    UnivariateDiffPoly R →ₐ[R] UnivariateDiffPoly R :=
  MvPolynomial.aeval fun p : Unit × ℕ ↦ compConjJet d φ p.2

/-- Action of `compConj` on constants $C(r)$. -/
theorem compConj_C (d : Derivation k R R) (φ : Rˣ) (r : R) :
    compConj d φ (C r) = C r := by exact MvPolynomial.aeval_C _ r

/-- Action of `compConj` on jet variables $Y^{(n)}$. -/
@[simp]
theorem compConj_jetVar (d : Derivation k R R) (φ : Rˣ) (n : ℕ) :
    compConj d φ (jetVar R n) = compConjJet d φ n := by exact MvPolynomial.aeval_X _ ((), n)

/-- Intertwining identity $(P')^\phi = \phi \cdot (P^\phi)^{\delta}$ where $\delta = \phi^{-1} d$.
-/
theorem compConj_diffPolyDeriv (d : Derivation k R R) (φ : Rˣ) (P : UnivariateDiffPoly R) :
    compConj d φ (diffPolyDeriv d P) =
      C (φ : R) * diffPolyDeriv ((↑φ⁻¹ : R) • d) (compConj d φ P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [diffPolyDeriv_C, compConj_C, compConj_C, diffPolyDeriv_C, ← map_mul]
    congr 1
    calc
      d r = ((φ : R) * (↑φ⁻¹ : R)) * d r := by rw [Units.mul_inv, one_mul]
      _ = (φ : R) * (((↑φ⁻¹ : R) • d) r) := by change _ = (φ : R) * ((↑φ⁻¹ : R) * d r); ring
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂, mul_add]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      diffPolyDeriv_jetVar, compConj_jetVar, compConj_jetVar, ih, map_mul, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, compConj_jetVar, compConjJet]
    ring

/-- Compositional conjugation by $\phi$ and by $\phi^{-1}$ (over $\phi^{-1} d$) are inverses. -/
theorem compConj_inv_compConj (d : Derivation k R R) (φ : Rˣ) (P : UnivariateDiffPoly R) :
    compConj ((↑φ⁻¹ : R) • d) φ⁻¹ (compConj d φ P) = P := by
  have hd : ((↑(φ⁻¹)⁻¹ : R) • ((↑φ⁻¹ : R) • d)) = d := by ext r; simp [← mul_assoc]
  have hjet : ∀ n : ℕ, compConj ((↑φ⁻¹ : R) • d) φ⁻¹ (compConjJet d φ n) = jetVar R n := by
    intro n
    induction n with
    | zero => rw [compConjJet, compConj_jetVar, compConjJet]
    | succ n ih =>
      rw [compConjJet, map_mul, compConj_C, compConj_diffPolyDeriv, hd, ih, diffPolyDeriv_jetVar,
        ← mul_assoc, ← map_mul, Units.mul_inv, C_1, one_mul]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, map_mul, ih, compConj_jetVar, hjet n]

/-- Compositional conjugation as an $R$-algebra automorphism of $R\{Y\}$. -/
noncomputable def compConjAlgEquiv (d : Derivation k R R) (φ : Rˣ) :
    UnivariateDiffPoly R ≃ₐ[R] UnivariateDiffPoly R :=
  AlgEquiv.ofAlgHom (compConj d φ) (compConj ((↑φ⁻¹ : R) • d) φ⁻¹)
    (AlgHom.ext fun P ↦ by
      have hd : ((↑(φ⁻¹)⁻¹ : R) • ((↑φ⁻¹ : R) • d)) = d := by ext r; simp [← mul_assoc]
      have h := compConj_inv_compConj ((↑φ⁻¹ : R) • d) φ⁻¹ P
      rwa [hd] at h)
    (AlgHom.ext (compConj_inv_compConj d φ))

/-- Inverse of `compConjAlgEquiv d φ` is `compConjAlgEquiv (φ⁻¹ • d) φ⁻¹`. -/
theorem compConjAlgEquiv_symm_eq (d : Derivation k R R) (φ : Rˣ) :
    (compConjAlgEquiv d φ).symm = compConjAlgEquiv ((↑φ⁻¹ : R) • d) φ⁻¹ := by
  ext P; rfl

/-- Evaluation invariance $P^\phi(y) = P(y)$ under rescaling the target derivation by
$f(\phi)^{-1}$. -/
theorem evalDiffPoly_compConj {d : Derivation k R R} {δ : Derivation k S S} {f : R →+* S}
    (hf : ∀ r : R, f (d r) = δ (f r)) (φ : Rˣ) (y : S) (P : UnivariateDiffPoly R) :
    evalDiffPoly f (⇑((↑(Units.map f.toMonoidHom φ)⁻¹ : S) • δ)) y (compConj d φ P) =
      evalDiffPoly f δ y P := by
  let ψ : Sˣ := Units.map f.toMonoidHom φ
  let δ' : Derivation k S S := (↑ψ⁻¹ : S) • δ
  change evalDiffPoly f δ' y (compConj d φ P) = evalDiffPoly f δ y P
  have hψ : f (φ : R) * (↑ψ⁻¹ : S) = 1 := Units.mul_inv ψ
  have hf' : ∀ r : R, f (((↑φ⁻¹ : R) • d) r) = δ' (f r) := by
    intro r
    have hinv : f (↑φ⁻¹ : R) = (↑ψ⁻¹ : S) :=
      congrArg Units.val (map_inv (Units.map f.toMonoidHom) φ)
    calc
      f (((↑φ⁻¹ : R) • d) r) = f ((↑φ⁻¹ : R) * d r) := rfl
      _ = f (↑φ⁻¹ : R) * f (d r) := map_mul f _ _
      _ = (↑ψ⁻¹ : S) * δ (f r) := by rw [hinv, hf r]
      _ = δ' (f r) := rfl
  have hjet : ∀ n : ℕ, evalDiffPoly f δ' y (compConjJet d φ n) = (⇑δ)^[n] y := by
    intro n
    induction n with
    | zero =>
      rw [compConjJet, evalDiffPoly_jetVar, Function.iterate_zero_apply,
        Function.iterate_zero_apply]
    | succ n ih =>
      rw [compConjJet, map_mul, evalDiffPoly_C, evalDiffPoly_diffPolyDeriv hf', ih]
      change f (φ : R) * ((↑ψ⁻¹ : S) * δ ((⇑δ)^[n] y)) = (⇑δ)^[n + 1] y
      rw [← mul_assoc, hψ, one_mul, Function.iterate_succ_apply']
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    rcases p with ⟨⟨⟩, n⟩
    rw [← jetVar_def, map_mul, map_mul, map_mul, ih, compConj_jetVar, hjet n, evalDiffPoly_jetVar]

private lemma isHomogeneous_one_compConjJet (d : Derivation k R R) (φ : Rˣ) (n : ℕ) :
    (compConjJet d φ n).IsHomogeneous 1 := by
  induction n with
  | zero => rw [compConjJet, jetVar_def]; exact MvPolynomial.isHomogeneous_X R ((), 0)
  | succ n ih =>
    rw [compConjJet]
    exact (isHomogeneous_one_diffPolyDeriv ((↑φ⁻¹ : R) • d) ih).C_mul (φ : R)

private lemma isHomogeneous_compConj {d : Derivation k R R} {φ : Rˣ} {m : ℕ}
    {P : UnivariateDiffPoly R} (hP : P.IsHomogeneous m) :
    (compConj d φ P).IsHomogeneous m := by
  unfold compConj
  simpa only [one_mul] using
    hP.aeval _ fun p ↦ isHomogeneous_one_compConjJet d φ p.2

/-- Compositional conjugation commutes with homogeneous components: $(P^\phi)_m = (P_m)^\phi$. -/
@[simp]
theorem homogPart_compConj (d : Derivation k R R) (φ : Rˣ) (m : ℕ) (P : UnivariateDiffPoly R) :
    homogPart m (compConj d φ P) = compConj d φ (homogPart m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  rw [Finset.sum_eq_single m]
  · rw [homogPart_def]
    exact MvPolynomial.homogeneousComponent_eq_self
      (isHomogeneous_compConj (MvPolynomial.homogeneousComponent_isHomogeneous m P))
  · intro i _ him
    rw [homogPart_def, MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_compConj (MvPolynomial.homogeneousComponent_isHomogeneous i P))]
    simp [him.symm]
  · intro hm
    rw [Finset.mem_range, not_lt] at hm
    have hlt : P.totalDegree < m := by omega
    rw [homogPart_def, MvPolynomial.homogeneousComponent_eq_zero m P hlt, map_zero, map_zero]

end Conjugations

/-! ### 4. Complexity triples, separants, and exact transformation laws -/

section ComplexityAndSeparant

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

private def JetBelow (n : ℕ) (Q : UnivariateDiffPoly R) : Prop :=
  ∀ k ≥ n, Q.degreeOf ((), k) = 0

private lemma jetBelow_C (n : ℕ) (r : R) : JetBelow n (C r : UnivariateDiffPoly R) :=
  fun _ _ ↦ MvPolynomial.degreeOf_C _ _

private lemma jetBelow_zero (n : ℕ) : JetBelow n (0 : UnivariateDiffPoly R) := by
  simpa using jetBelow_C n (0 : R)

private lemma jetBelow_one (n : ℕ) : JetBelow n (1 : UnivariateDiffPoly R) := by
  simpa using jetBelow_C n (1 : R)

private lemma jetBelow_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {Q : UnivariateDiffPoly R}
    (hQ : JetBelow n₁ Q) : JetBelow n₂ Q :=
  fun k hk ↦ hQ k (le_trans h hk)

private lemma jetBelow_add {n : ℕ} {P Q : UnivariateDiffPoly R}
    (hP : JetBelow n P) (hQ : JetBelow n Q) : JetBelow n (P + Q) := by
  classical
  intro k hk
  have hle := MvPolynomial.degreeOf_add_le ((), k) P Q
  rw [hP k hk, hQ k hk, max_self] at hle
  exact Nat.eq_zero_of_le_zero hle

private lemma jetBelow_mul {n : ℕ} {P Q : UnivariateDiffPoly R}
    (hP : JetBelow n P) (hQ : JetBelow n Q) : JetBelow n (P * Q) := by
  classical
  intro k hk
  have hle := MvPolynomial.degreeOf_mul_le ((), k) P Q
  rw [hP k hk, hQ k hk, add_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

private lemma jetBelow_jetVar {j n : ℕ} (hj : j < n) : JetBelow n (jetVar R j) := by
  classical
  intro k hk
  by_cases hnt : Nontrivial R
  · rw [jetVar_def, MvPolynomial.degreeOf_X]
    simp [show k ≠ j by omega]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (jetVar R j) 0, ← C_0, MvPolynomial.degreeOf_C]

private lemma jetBelow_jetOrder_le {n : ℕ} {Q : UnivariateDiffPoly R}
    (hQ : JetBelow (n + 1) Q) : jetOrder Q ≤ n :=
  jetOrder_le_iff.mpr fun m hm ↦ hQ m (by omega)

private lemma jetBelow_pderiv_eq_zero {n : ℕ} {Q : UnivariateDiffPoly R}
    (hQ : JetBelow n Q) : MvPolynomial.pderiv ((), n) Q = 0 := by
  ext s
  rw [MvPolynomial.coeff_pderiv]
  change Q.coeff (s + Finsupp.single ((), n) 1) * _ = 0
  by_cases h0 : Q.coeff (s + Finsupp.single ((), n) 1) = 0
  · rw [h0, zero_mul]
  · exfalso
    classical
    let t : (Unit × ℕ) →₀ ℕ := s + Finsupp.single ((), n) 1
    have hs : t ∈ Q.support := MvPolynomial.mem_support_iff.mpr h0
    have hle : t ((), n) ≤ Q.degreeOf ((), n) := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun u : (Unit × ℕ) →₀ ℕ ↦ u ((), n)) hs
    have ht : t ((), n) = s ((), n) + 1 := by simp [t]
    rw [hQ n le_rfl, ht] at hle
    omega

private lemma jetBelow_succ_diffPolyDeriv (d : Derivation k R R) {n : ℕ}
    {Q : UnivariateDiffPoly R} (hQ : JetBelow n Q) :
    JetBelow (n + 1) (diffPolyDeriv d Q) := by
  have hsum : ∀ (t : Finset ((Unit × ℕ) →₀ ℕ))
      (f : ((Unit × ℕ) →₀ ℕ) → UnivariateDiffPoly R),
      (∀ i ∈ t, JetBelow (n + 1) (f i)) → JetBelow (n + 1) (∑ i ∈ t, f i) := by
    intro t f hf
    classical
    induction t using Finset.induction with
    | empty => exact jetBelow_zero (n + 1)
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact jetBelow_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hXpow : ∀ (j e : ℕ), j < n →
      JetBelow n (jetVar R j ^ e) ∧ JetBelow (n + 1) (diffPolyDeriv d (jetVar R j ^ e)) := by
    intro j e hj
    induction e with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero]
      exact ⟨jetBelow_one n, jetBelow_zero (n + 1)⟩
    | succ e ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, diffPolyDeriv_jetVar]
      refine ⟨jetBelow_mul ih.1 (jetBelow_jetVar hj), jetBelow_add ?_ ?_⟩
      · exact jetBelow_mul (jetBelow_mono (Nat.le_succ n) ih.1)
          (jetBelow_jetVar (Nat.succ_lt_succ hj))
      · exact jetBelow_mul (jetBelow_mono (Nat.le_succ n) (jetBelow_jetVar hj)) ih.2
  have hprod : ∀ (s : (Unit × ℕ) →₀ ℕ) (u : Finset (Unit × ℕ)),
      (∀ p ∈ u, p.2 < n) →
      JetBelow n (∏ p ∈ u, jetVar R p.2 ^ s p) ∧
        JetBelow (n + 1) (diffPolyDeriv d (∏ p ∈ u, jetVar R p.2 ^ s p)) := by
    intro s u hu
    classical
    induction u using Finset.induction with
    | empty =>
      rw [Finset.prod_empty, Derivation.map_one_eq_zero]
      exact ⟨jetBelow_one n, jetBelow_zero (n + 1)⟩
    | insert p u hp ih =>
      rcases p with ⟨⟨⟩, j⟩
      have hj : j < n := hu ((), j) (Finset.mem_insert_self _ _)
      have ih' := ih fun q hq ↦ hu q (Finset.mem_insert_of_mem hq)
      have hje := hXpow j (s ((), j)) hj
      rw [Finset.prod_insert hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine ⟨jetBelow_mul hje.1 ih'.1, jetBelow_add ?_ ?_⟩
      · exact jetBelow_mul (jetBelow_mono (Nat.le_succ n) hje.1) ih'.2
      · exact jetBelow_mul (jetBelow_mono (Nat.le_succ n) ih'.1) hje.2
  have hQeq := MvPolynomial.as_sum Q
  have hD : diffPolyDeriv d Q = ∑ x ∈ Q.support, diffPolyDeriv d (monomial x (Q.coeff x)) := by
    conv_lhs => rw [hQeq]
    rw [map_sum]
  rw [hD]
  refine hsum Q.support _ fun s hs ↦ ?_
  have hs_lt : ∀ p ∈ s.support, p.2 < n := by
    rintro ⟨⟨⟩, j⟩ hj
    by_contra hge
    push Not at hge
    classical
    have hle : s ((), j) ≤ Q.degreeOf ((), j) := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : (Unit × ℕ) →₀ ℕ ↦ t ((), j)) hs
    rw [hQ j hge] at hle
    exact (Finsupp.mem_support_iff.mp hj) (Nat.eq_zero_of_le_zero hle)
  have hmon : (monomial s (Q.coeff s) : UnivariateDiffPoly R) =
      C (Q.coeff s) * ∏ p ∈ s.support, jetVar R p.2 ^ s p := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]; rfl
  rw [hmon, Derivation.leibniz, smul_eq_mul, smul_eq_mul, diffPolyDeriv_C]
  have hp := hprod s s.support hs_lt
  exact jetBelow_add (jetBelow_mul (jetBelow_C _ _) hp.2)
    (jetBelow_mul (jetBelow_mono (Nat.le_succ n) hp.1) (jetBelow_C _ _))

private lemma mulConj_jet_triangular (d : Derivation k R R) (a : R) (n : ℕ) :
    ∃ Q : UnivariateDiffPoly R,
      (⇑(diffPolyDeriv d))^[n] (C a * diffIndet R) = C a * jetVar R n + Q ∧ JetBelow n Q := by
  induction n with
  | zero => exact ⟨0, by simp, jetBelow_zero 0⟩
  | succ n ih =>
    rcases ih with ⟨Q, hQ, hJB⟩
    refine ⟨C (d a) * jetVar R n + diffPolyDeriv d Q, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hQ, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        diffPolyDeriv_C, diffPolyDeriv_jetVar]
      ring
    · exact jetBelow_add (jetBelow_mul (jetBelow_C _ _) (jetBelow_jetVar (Nat.lt_succ_self n)))
        (jetBelow_succ_diffPolyDeriv d hJB)

private lemma compConjJet_triangular (d : Derivation k R R) (φ : Rˣ) (n : ℕ) :
    ∃ Q : UnivariateDiffPoly R,
      compConjJet d φ n = C ((φ : R) ^ n) * jetVar R n + Q ∧ JetBelow n Q := by
  induction n with
  | zero => exact ⟨0, by simp [compConjJet], jetBelow_zero 0⟩
  | succ n ih =>
    rcases ih with ⟨Q, hQ, hJB⟩
    let δ := (↑φ⁻¹ : R) • d
    refine ⟨C ((φ : R) * δ ((φ : R) ^ n)) * jetVar R n + C (φ : R) * diffPolyDeriv δ Q, ?_, ?_⟩
    · rw [compConjJet, hQ, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        diffPolyDeriv_C, diffPolyDeriv_jetVar, pow_succ', map_mul, map_mul]
      change C (φ : R) * (C ((φ : R) ^ n) * jetVar R (n + 1) + jetVar R n * C (δ ((φ : R) ^ n)) +
        diffPolyDeriv δ Q) = _
      ring
    · exact jetBelow_add
        (jetBelow_mul (jetBelow_C _ _) (jetBelow_jetVar (Nat.lt_succ_self n)))
        (jetBelow_mul (jetBelow_C _ _) (jetBelow_succ_diffPolyDeriv δ hJB))

private lemma jetOrder_mulConj_jet_le (d : Derivation k R R) (a : R) (n : ℕ) :
    jetOrder ((⇑(diffPolyDeriv d))^[n] (C a * diffIndet R)) ≤ n := by
  rcases mulConj_jet_triangular d a n with ⟨Q, hQ, hJB⟩
  rw [hQ]
  refine jetBelow_jetOrder_le (jetBelow_add ?_ (jetBelow_mono (Nat.le_succ n) hJB))
  exact jetBelow_mul (jetBelow_C _ _) (jetBelow_jetVar (Nat.lt_succ_self n))

private lemma jetOrder_compConjJet_le (d : Derivation k R R) (φ : Rˣ) (n : ℕ) :
    jetOrder (compConjJet d φ n) ≤ n := by
  rcases compConjJet_triangular d φ n with ⟨Q, hQ, hJB⟩
  rw [hQ]
  refine jetBelow_jetOrder_le (jetBelow_add ?_ (jetBelow_mono (Nat.le_succ n) hJB))
  exact jetBelow_mul (jetBelow_C _ _) (jetBelow_jetVar (Nat.lt_succ_self n))

/-- Multiplicative conjugation does not increase `jetOrder`. -/
theorem jetOrder_mulConj_le (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    jetOrder (mulConj d a P) ≤ jetOrder P := by
  exact jetOrder_aeval_le (jetOrder_mulConj_jet_le d a) P

/-- Multiplicative conjugation by a unit preserves `jetOrder`. -/
@[simp]
theorem jetOrder_mulConj_unit (d : Derivation k R R) (u : Rˣ) (P : UnivariateDiffPoly R) :
    jetOrder (mulConj d (u : R) P) = jetOrder P := by
  apply le_antisymm (jetOrder_mulConj_le d (u : R) P)
  calc
    jetOrder P = jetOrder (mulConj d (↑u⁻¹ : R) (mulConj d (u : R) P)) := by simp [mulConj_mulConj]
    _ ≤ jetOrder (mulConj d (u : R) P) := jetOrder_mulConj_le d (↑u⁻¹ : R) _

/-- Compositional conjugation preserves `jetOrder`. -/
@[simp]
theorem jetOrder_compConj (d : Derivation k R R) (φ : Rˣ) (P : UnivariateDiffPoly R) :
    jetOrder (compConj d φ P) = jetOrder P := by
  apply le_antisymm (jetOrder_aeval_le (jetOrder_compConjJet_le d φ) P)
  calc
    jetOrder P = jetOrder (compConj ((↑φ⁻¹ : R) • d) φ⁻¹ (compConj d φ P)) := by
      rw [compConj_inv_compConj]
    _ ≤ jetOrder (compConj d φ P) :=
      jetOrder_aeval_le (jetOrder_compConjJet_le ((↑φ⁻¹ : R) • d) φ⁻¹) _

/-- Multiplicative conjugation does not increase `totalDegree`. -/
theorem totalDegree_mulConj_le (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    (mulConj d a P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hlt
  push Not at hlt
  have hcomp : homogPart (s.sum fun _ e ↦ e) (mulConj d a P) = 0 := by
    rw [homogPart_mulConj, homogPart_def,
      MvPolynomial.homogeneousComponent_eq_zero _ P hlt, map_zero]
  have hdeg : s.degree = (s.sum fun _ e ↦ e) := rfl
  have hcoeff : (homogPart (s.sum fun _ e ↦ e) (mulConj d a P)).coeff s ≠ 0 := by
    rw [homogPart_def, MvPolynomial.coeff_homogeneousComponent]
    simpa [hdeg] using MvPolynomial.mem_support_iff.mp hs
  rw [hcomp] at hcoeff
  exact hcoeff (by simp)

/-- Multiplicative conjugation by a unit preserves `totalDegree`. -/
@[simp]
theorem totalDegree_mulConj_unit (d : Derivation k R R) (u : Rˣ) (P : UnivariateDiffPoly R) :
    (mulConj d (u : R) P).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_mulConj_le d (u : R) P)
  calc
    P.totalDegree = (mulConj d (↑u⁻¹ : R) (mulConj d (u : R) P)).totalDegree := by
      simp [mulConj_mulConj]
    _ ≤ (mulConj d (u : R) P).totalDegree := totalDegree_mulConj_le d (↑u⁻¹ : R) _

/-- Compositional conjugation preserves `totalDegree`. -/
@[simp]
theorem totalDegree_compConj (d : Derivation k R R) (φ : Rˣ) (P : UnivariateDiffPoly R) :
    (compConj d φ P).totalDegree = P.totalDegree := by
  have hle : ∀ (d' : Derivation k R R) (ψ : Rˣ) (Q : UnivariateDiffPoly R),
      (compConj d' ψ Q).totalDegree ≤ Q.totalDegree := by
    intro d' ψ Q
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    have hcomp : homogPart (s.sum fun _ e ↦ e) (compConj d' ψ Q) = 0 := by
      rw [homogPart_compConj, homogPart_def,
        MvPolynomial.homogeneousComponent_eq_zero _ Q hlt, map_zero]
    have hdeg : s.degree = (s.sum fun _ e ↦ e) := rfl
    have hcoeff : (homogPart (s.sum fun _ e ↦ e) (compConj d' ψ Q)).coeff s ≠ 0 := by
      rw [homogPart_def, MvPolynomial.coeff_homogeneousComponent]
      simpa [hdeg] using MvPolynomial.mem_support_iff.mp hs
    rw [hcomp] at hcoeff
    exact hcoeff (by simp)
  apply le_antisymm (hle d φ P)
  calc
    P.totalDegree = (compConj ((↑φ⁻¹ : R) • d) φ⁻¹ (compConj d φ P)).totalDegree := by
      rw [compConj_inv_compConj]
    _ ≤ (compConj d φ P).totalDegree := hle _ _ _

/-- The Ritt--Kolchin complexity $\mathrm{c}(P) = (\mathrm{order}(P), \deg_{Y^{(r)}}(P), \deg(P))
\in \mathbb{N}^3$ of $P \in R\{Y\}$, assigning $(0, 0, 0)$ to elements of $R$. -/
noncomputable def jetComplexity (P : UnivariateDiffPoly R) : ℕ × ℕ × ℕ :=
  let r := jetOrder P
  (r, P.degreeOf ((), r), P.totalDegree)

/-- Definitional unfolding of `DifferentialJet.jetComplexity`. -/
theorem jetComplexity_def (P : UnivariateDiffPoly R) :
    jetComplexity P = (jetOrder P, P.degreeOf ((), jetOrder P), P.totalDegree) := by rfl

/-- Strict lexicographic ordering on complexity triples in $\mathbb{N} \times (\mathbb{N} \times
\mathbb{N})$. -/
def JetComplexityLT (c₁ c₂ : ℕ × ℕ × ℕ) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) c₁ c₂

/-- Definitional characterization of `JetComplexityLT`. -/
theorem jetComplexityLT_iff {c₁ c₂ : ℕ × ℕ × ℕ} :
    JetComplexityLT c₁ c₂ ↔
      c₁.1 < c₂.1 ∨ (c₁.1 = c₂.1 ∧ (c₁.2.1 < c₂.2.1 ∨ (c₁.2.1 = c₂.2.1 ∧ c₁.2.2 < c₂.2.2))) := by
  rcases c₁ with ⟨r₁, s₁, t₁⟩
  rcases c₂ with ⟨r₂, s₂, t₂⟩
  simp [JetComplexityLT, Prod.lex_def]

/-- `JetComplexityLT` is a strict transitive relation. -/
theorem JetComplexityLT.trans {a b c : ℕ × ℕ × ℕ}
    (hab : JetComplexityLT a b) (hbc : JetComplexityLT b c) : JetComplexityLT a c := by
  rw [jetComplexityLT_iff] at hab hbc ⊢; omega

/-- `JetComplexityLT` is well-founded. -/
theorem wellFounded_jetComplexityLT : WellFounded JetComplexityLT :=
  WellFounded.prod_lex Nat.lt_wfRel.wf
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

/-- Complexity of any scalar constant $C(r)$ is $(0, 0, 0)$. -/
@[simp]
theorem jetComplexity_C (r : R) : jetComplexity (C r : UnivariateDiffPoly R) = (0, 0, 0) := by
  simp [jetComplexity]

/-- Additive conjugation preserves complexity: $\mathrm{c}(P_{+a}) = \mathrm{c}(P)$. -/
@[simp]
theorem jetComplexity_addConj (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    jetComplexity (addConj d a P) = jetComplexity P := by simp [jetComplexity]

private lemma degreeOf_jetVar_self_le_one (r : ℕ) :
    (jetVar R r).degreeOf ((), r) ≤ 1 := by
  classical
  by_cases hnt : Nontrivial R
  · rw [jetVar_def, MvPolynomial.degreeOf_X]; simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (jetVar R r) 0, ← C_0, MvPolynomial.degreeOf_C]
    exact Nat.zero_le 1

private lemma degreeOf_top_mulConj_le (d : Derivation k R R) (a : R) {r : ℕ}
    {P : UnivariateDiffPoly R} (hP : jetOrder P ≤ r) :
    (mulConj d a P).degreeOf ((), r) ≤ P.degreeOf ((), r) := by
  classical
  refine degreeOf_aeval_le_of_triangular r ?_ ?_ hP
  · intro m hm
    exact degreeOf_eq_zero_of_jetOrder_lt (lt_of_le_of_lt (jetOrder_mulConj_jet_le d a m) hm)
  · rcases mulConj_jet_triangular d a r with ⟨Q, hQ, hJB⟩
    rw [hQ]
    refine le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact degreeOf_jetVar_self_le_one r
    · rw [hJB r le_rfl]; exact Nat.zero_le 1

private lemma degreeOf_top_compConj_le (d : Derivation k R R) (φ : Rˣ) {r : ℕ}
    {P : UnivariateDiffPoly R} (hP : jetOrder P ≤ r) :
    (compConj d φ P).degreeOf ((), r) ≤ P.degreeOf ((), r) := by
  classical
  refine degreeOf_aeval_le_of_triangular r ?_ ?_ hP
  · intro m hm
    exact degreeOf_eq_zero_of_jetOrder_lt (lt_of_le_of_lt (jetOrder_compConjJet_le d φ m) hm)
  · rcases compConjJet_triangular d φ r with ⟨Q, hQ, hJB⟩
    rw [hQ]
    refine le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact degreeOf_jetVar_self_le_one r
    · rw [hJB r le_rfl]; exact Nat.zero_le 1

/-- Multiplicative conjugation by a unit preserves complexity:
$\mathrm{c}(P_{\times u}) = \mathrm{c}(P)$. -/
@[simp]
theorem jetComplexity_mulConj_unit (d : Derivation k R R) (u : Rˣ) (P : UnivariateDiffPoly R) :
    jetComplexity (mulConj d (u : R) P) = jetComplexity P := by
  rw [jetComplexity_def, jetComplexity_def]
  refine Prod.ext (jetOrder_mulConj_unit d u P) (Prod.ext ?_ (totalDegree_mulConj_unit d u P))
  rw [jetOrder_mulConj_unit]
  apply le_antisymm (degreeOf_top_mulConj_le d (u : R) le_rfl)
  have hord : jetOrder (mulConj d (u : R) P) ≤ jetOrder P := by rw [jetOrder_mulConj_unit]
  calc
    P.degreeOf ((), jetOrder P) =
        (mulConj d (↑u⁻¹ : R) (mulConj d (u : R) P)).degreeOf ((), jetOrder P) := by
      simp [mulConj_mulConj]
    _ ≤ (mulConj d (u : R) P).degreeOf ((), jetOrder P) :=
      degreeOf_top_mulConj_le d (↑u⁻¹ : R) hord

/-- Compositional conjugation preserves complexity: $\mathrm{c}(P^\phi) = \mathrm{c}(P)$. -/
@[simp]
theorem jetComplexity_compConj (d : Derivation k R R) (φ : Rˣ) (P : UnivariateDiffPoly R) :
    jetComplexity (compConj d φ P) = jetComplexity P := by
  rw [jetComplexity_def, jetComplexity_def]
  refine Prod.ext (jetOrder_compConj d φ P) (Prod.ext ?_ (totalDegree_compConj d φ P))
  rw [jetOrder_compConj]
  apply le_antisymm (degreeOf_top_compConj_le d φ le_rfl)
  have hord : jetOrder (compConj d φ P) ≤ jetOrder P := by rw [jetOrder_compConj]
  calc
    P.degreeOf ((), jetOrder P) =
        (compConj ((↑φ⁻¹ : R) • d) φ⁻¹ (compConj d φ P)).degreeOf ((), jetOrder P) := by
      rw [compConj_inv_compConj]
    _ ≤ (compConj d φ P).degreeOf ((), jetOrder P) :=
      degreeOf_top_compConj_le ((↑φ⁻¹ : R) • d) φ⁻¹ hord

/-- The separant $S_P := \frac{\partial P}{\partial Y^{(r)}} \in R\{Y\}$ of $P \in R\{Y\}$, where
$r = \mathrm{order}(P)$. -/
noncomputable def separant (P : UnivariateDiffPoly R) : UnivariateDiffPoly R :=
  MvPolynomial.pderiv ((), jetOrder P) P

/-- Definitional unfolding of `DifferentialJet.separant`. -/
theorem separant_def (P : UnivariateDiffPoly R) :
    separant P = MvPolynomial.pderiv ((), jetOrder P) P := by rfl

/-- Separant of a scalar constant $C(r)$ is $0$. -/
@[simp]
theorem separant_C (r : R) : separant (C r : UnivariateDiffPoly R) = 0 := by simp [separant]

/-- For every non-constant differential polynomial $P \in R\{Y\} \setminus R$ (i.e.,
$\mathrm{totalDegree}(P) > 0$), the separant has strictly smaller complexity:
$\mathrm{c}(S_P) < \mathrm{c}(P)$. -/
theorem jetComplexity_separant_lt {P : UnivariateDiffPoly R} (hP : 0 < P.totalDegree) :
    JetComplexityLT (jetComplexity (separant P)) (jetComplexity P) := by
  classical
  have hord_le : jetOrder (separant P) ≤ jetOrder P := by
    rw [jetOrder_le_iff]
    intro m hm
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_eq_zero]
    intro s hs
    by_contra hne
    rw [MvPolynomial.mem_support_iff, separant_def, MvPolynomial.coeff_pderiv] at hs
    have hsP : s + Finsupp.single ((), jetOrder P) 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      exact hs (by rw [h0, zero_mul])
    have hp : ((), m) ∈ (s + Finsupp.single ((), jetOrder P) 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
    exact hm.not_ge (snd_le_jetOrder_of_mem_support hsP hp)
  rw [jetComplexityLT_iff, jetComplexity_def, jetComplexity_def]
  dsimp only
  rcases lt_or_eq_of_le hord_le with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hdeg_pos : 0 < P.degreeOf ((), jetOrder P) := by
      rcases Nat.eq_zero_or_pos (jetOrder P) with hr0 | hrpos
      · by_contra h0
        push Not at h0
        have hall : ∀ p : Unit × ℕ, P.degreeOf p = 0 := by
          rintro ⟨⟨⟩, m⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simpa [hr0] using Nat.eq_zero_of_le_zero h0
          · exact degreeOf_eq_zero_of_jetOrder_lt (hr0 ▸ hm)
        have htot : P.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree_eq_zero_iff]
          intro s hs p
          have hle : s p ≤ P.degreeOf p := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun t : (Unit × ℕ) →₀ ℕ ↦ t p) hs
          exact le_antisymm (hall p ▸ hle) (Nat.zero_le _)
        omega
      · exact degreeOf_jetOrder_pos_of_pos hrpos
    left
    rw [heq]
    have hle_sub : (separant P).degreeOf ((), jetOrder P) ≤ P.degreeOf ((), jetOrder P) - 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      simp only [Finset.sup_le_iff, MvPolynomial.mem_support_iff]
      intro s hs
      rw [separant_def, MvPolynomial.coeff_pderiv] at hs
      let t : (Unit × ℕ) →₀ ℕ := s + Finsupp.single ((), jetOrder P) 1
      have hmemP : t ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        exact hs (by rw [h0, zero_mul])
      have hsup : t ((), jetOrder P) ≤ P.degreeOf ((), jetOrder P) := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun u : (Unit × ℕ) →₀ ℕ ↦ u ((), jetOrder P)) hmemP
      have ht : t ((), jetOrder P) = s ((), jetOrder P) + 1 := by simp [t]
      omega
    omega

/-- Separant of an additive conjugate: $S_{P_{+a}} = (S_P)_{+a}$. -/
@[simp]
theorem separant_addConj (d : Derivation k R R) (a : R) (P : UnivariateDiffPoly R) :
    separant (addConj d a P) = addConj d a (separant P) := by
  rw [separant_def, jetOrder_addConj, addConj_def, MvPolynomial.pderiv_taylor, separant_def]

/-- Separant of a multiplicative conjugate by a unit:
$S_{P_{\times u}} = u \cdot (S_P)_{\times u}$. -/
@[simp]
theorem separant_mulConj_unit (d : Derivation k R R) (u : Rˣ) (P : UnivariateDiffPoly R) :
    separant (mulConj d (u : R) P) = C (u : R) * mulConj d (u : R) (separant P) := by
  rw [separant_def, jetOrder_mulConj_unit, separant_def]
  unfold mulConj
  refine pderiv_top_aeval_of_triangular
    (g := fun p : Unit × ℕ ↦ (⇑(diffPolyDeriv d))^[p.2] (C (u : R) * diffIndet R))
    (c := fun _ ↦ (u : R))
    (jetOrder_mulConj_jet_le d (u : R)) (fun n ↦ ?_) P
  rcases mulConj_jet_triangular d (u : R) n with ⟨Q, hQ, hJB⟩
  rw [hQ, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero,
    add_zero, jetVar_def, MvPolynomial.pderiv_X_self, mul_one, jetBelow_pderiv_eq_zero hJB,
    add_zero]

/-- Separant of a compositional conjugate by a unit:
$S_{P^\phi} = \phi^{\mathrm{order}(P)} (S_P)^\phi$. -/
@[simp]
theorem separant_compConj (d : Derivation k R R) (φ : Rˣ) (P : UnivariateDiffPoly R) :
    separant (compConj d φ P) = C ((φ : R) ^ jetOrder P) * compConj d φ (separant P) := by
  rw [separant_def, jetOrder_compConj, separant_def]
  unfold compConj
  refine pderiv_top_aeval_of_triangular (g := fun p : Unit × ℕ ↦ compConjJet d φ p.2)
    (jetOrder_compConjJet_le d φ) (fun n ↦ ?_) P
  rcases compConjJet_triangular d φ n with ⟨Q, hQ, hJB⟩
  rw [hQ, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero,
    add_zero, jetVar_def, MvPolynomial.pderiv_X_self, mul_one, jetBelow_pderiv_eq_zero hJB,
    add_zero]

/-- Concrete non-vacuity benchmark over $\mathbb{Q}$: the quadratic order-$2$ differential
polynomial $P = Y Y'' + Y'$ has order $2$, complexity $(2, 1, 2)$, and nonzero separant $S_P = Y$
of strictly smaller complexity $(0, 1, 1)$. -/
theorem separant_quadJet_rat_ne_zero :
    let P : UnivariateDiffPoly ℚ := jetVar ℚ 0 * jetVar ℚ 2 + jetVar ℚ 1
    jetOrder P = 2 ∧ separant P = jetVar ℚ 0 ∧ separant P ≠ 0 := by
  intro P
  have hP2 : MvPolynomial.pderiv ((), 2) P = jetVar ℚ 0 := by
    simp [P, jetVar, Derivation.leibniz]
  have hord_le : jetOrder P ≤ 2 := by
    refine le_trans (jetOrder_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (jetOrder_mul_le _ _) (max_le (by simp) (by simp))
  have hord_ge : 2 ≤ jetOrder P := by
    by_contra hlt
    push Not at hlt
    have h0 := pderiv_eq_zero_of_jetOrder_lt hlt
    rw [hP2, jetVar_def] at h0
    exact MvPolynomial.X_ne_zero ((), 0) h0
  have hord : jetOrder P = 2 := le_antisymm hord_le hord_ge
  refine ⟨hord, ?_, ?_⟩
  · rw [separant_def, hord, hP2]
  · rw [separant_def, hord, hP2, jetVar_def]
    exact MvPolynomial.X_ne_zero ((), 0)

end ComplexityAndSeparant

end DifferentialJet
