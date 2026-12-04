module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Envelope
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.SmallTripling

import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.NormalForm

/-!
# The Breuillard–Green–Tao Structure Theorem on Finite Approximate Groups

This module re-exports the (under standard Lean axioms) coset nilprogression, virtually nilpotent
envelope, Ruzsa
triangle, small-tripling, and Gromov recovery infrastructure from
`PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Envelope` and
`PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.SmallTripling`, proves (Lean with
standard axioms)
base-case witnesses on `Multiplicative ℤ` and `Equiv.Perm (Fin 3)` and hypothesis-sharpness
counterexamples on `FreeGroup (Fin 2)`, and proves the canonical Breuillard–Green–Tao
structure theorem (`Group.breuillardGreenTao_cosetNilprogression`) together with its unconditional
consequences under standard Lean axioms.

## Main declarations

* `Group.isApproximateSubgroup_intSymmGenSet`, `Group.exists_cosetNilprogression_intSymmGenSet`,
  `Group.exists_cosetNilprogression_perm_fin_three`,
  `Group.isApproximateSubgroup_univ_freeGroup_fin_two`,
  `Group.not_exists_cosetNilprogression_cover_univ_freeGroup_fin_two`,
  `Group.not_exists_isVirtuallyNilpotentEnvelope_univ_freeGroup_fin_two`,
  `Group.exists_finite_symm_not_covered_by_cosetNilprogression_freeGroup_fin_two`: proved under
  standard Lean axioms, base-case witnesses on `Multiplicative ℤ` and `Equiv.Perm (Fin 3)` and
  hypothesis-sharpness
  counterexamples on `FreeGroup (Fin 2)`.
* `Group.breuillardGreenTao_cosetNilprogression`, `Group.breuillardGreenTaoCosetNilprogression`,
  `Group.breuillardGreenTaoVirtualNilpotentEnvelope`,
  `Group.exists_cosetNilprogression_of_small_tripling`,
  `Group.exists_nilpotent_finiteIndex_of_cayleyGrowth_le`,
  `Group.isVirtuallyNilpotent_of_hasPolynomialGrowthSet`: proved under standard Lean axioms,
  Breuillard–Green–Tao structure
  theorem and its unconditional consequences (including quantitative and qualitative Gromov
  polynomial growth).
-/

@[expose] public section

open Set
open scoped Pointwise commutatorElement

namespace Group

/-! ### Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Under standard Lean axioms, abelian approximate-subgroup base case: the standard symmetric
generating set
$\{1, \mathrm{ofAdd}(1), \mathrm{ofAdd}(-1)\} \subseteq \mathrm{Multiplicative}\ \mathbb{Z}$ is a
$2$-approximate subgroup. -/
theorem isApproximateSubgroup_intSymmGenSet : IsApproximateSubgroup 2 intSymmGenSet := by
  rw [isApproximateSubgroup_iff_exists_finset]
  let X : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
  refine ⟨one_mem_intSymmGenSet, inv_intSymmGenSet, X, ?_, ?_⟩
  · exact_mod_cast Finset.card_le_two
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have hX1 : Multiplicative.ofAdd (1 : ℤ) ∈ (X : Set (Multiplicative ℤ)) := by simp [X]
    have hXm1 : Multiplicative.ofAdd (-1 : ℤ) ∈ (X : Set (Multiplicative ℤ)) := by simp [X]
    rcases mem_intSymmGenSet_iff.mp ha with rfl | rfl | rfl
    · exact ⟨Multiplicative.ofAdd 1, hX1, b, hb, rfl⟩
    · exact ⟨Multiplicative.ofAdd (-1), hXm1, b, hb, rfl⟩
    · rcases mem_intSymmGenSet_iff.mp hb with rfl | rfl | rfl
      · exact ⟨Multiplicative.ofAdd 1, hX1, 1, one_mem_intSymmGenSet, by simp⟩
      · exact ⟨Multiplicative.ofAdd (-1), hXm1, 1, one_mem_intSymmGenSet, by simp⟩
      · refine ⟨Multiplicative.ofAdd 1, hX1, Multiplicative.ofAdd (-1),
          mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl)), ?_⟩
        dsimp only
        rw [← ofAdd_add, add_neg_cancel, ofAdd_zero, mul_one]

private lemma carrier_intCosetNilprogressionWitness :
    intCosetNilprogressionWitness.carrier = intSymmGenSet := by
  have hgen : (intCosetNilprogressionWitness.normalizerGen 0 : Multiplicative ℤ) =
      Multiplicative.ofAdd 1 := rfl
  have hcnt : ∀ v : List (Fin 1 × Bool), (v.countP fun p ↦ p.1 == 0) = v.length := fun v ↦ by
    induction v with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.countP_cons, List.length_cons, ih]
      simp [Subsingleton.elim hd.1 0]
  rw [CosetNilprogression.carrier_def, intCosetNilprogressionWitness_finitePart, Subgroup.coe_bot,
    Set.singleton_mul]
  ext x
  simp only [Set.mem_image, mem_noncommProgression_iff, one_mul, exists_eq_right,
    mem_intSymmGenSet_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw0 : ((w.countP fun p ↦ p.1 == 0) : ℤ) ≤ 1 := by
      simpa only [intCosetNilprogressionWitness_scale_apply, Int.floor_one] using hw 0
    have hlen : w.length ≤ 1 := by have := hcnt w; omega
    rcases w with _ | ⟨⟨i, (_ | _)⟩, _ | _⟩
    · exact Or.inr (Or.inr rfl)
    · fin_cases i
      refine Or.inr (Or.inl ?_)
      simp [hgen, ← ofAdd_neg]
    · simp at hlen
    · fin_cases i
      refine Or.inl ?_
      simp [hgen]
    · simp at hlen
  · rintro (rfl | rfl | rfl)
    · refine ⟨[(0, true)], fun i ↦ ?_, ?_⟩
      · fin_cases i; simp [intCosetNilprogressionWitness_scale_apply]
      · simp [hgen]
    · refine ⟨[(0, false)], fun i ↦ ?_, ?_⟩
      · fin_cases i; simp [intCosetNilprogressionWitness_scale_apply]
      · simp [hgen, ← ofAdd_neg]
    · refine ⟨[], fun i ↦ ?_, rfl⟩
      fin_cases i; simp [intCosetNilprogressionWitness_scale_apply]

/-- Under standard Lean axioms, abelian base case of the Breuillard–Green–Tao structure
conclusion: the $2$-approximate
subgroup `Group.intSymmGenSet` in `Multiplicative ℤ` is covered by $X = \{1\}$ and the rank-$1$,
step-$1$ normal-form coset nilprogression `Group.intCosetNilprogressionWitness.carrier`. -/
theorem exists_cosetNilprogression_intSymmGenSet :
    ∃ (X P : Set (Multiplicative ℤ)) (r s : ℕ),
      X.Finite ∧ X ⊆ intSymmGenSet ^ 4 ∧ r ≤ 1 ∧ s ≤ 1 ∧
      IsCosetNilprogressionInNormalForm P r s 1 ∧ P ⊆ intSymmGenSet ^ 4 ∧
      (X.ncard : ℝ) ≤ 1 ∧ intSymmGenSet ⊆ X * P := by
  refine ⟨{1}, intCosetNilprogressionWitness.carrier, 1, 1, Set.finite_singleton 1,
    Set.singleton_subset_iff.mpr (Set.one_mem_pow one_mem_intSymmGenSet), le_rfl, le_rfl,
    isCosetNilprogressionInNormalForm_intWitness, ?_, by simp, ?_⟩
  · rw [carrier_intCosetNilprogressionWitness]
    exact Set.subset_pow one_mem_intSymmGenSet (by decide)
  · rw [carrier_intCosetNilprogressionWitness]; simp

/-- Under standard Lean axioms, nonabelian finite base case: the whole group `Set.univ` of
$\mathrm{Perm}(\mathrm{Fin}\ 3)$ satisfies the Breuillard–Green–Tao coset nilprogression
conclusion with rank $0$, step $0$, and normal-form constant $1$. -/
theorem exists_cosetNilprogression_perm_fin_three :
    ∃ (X P : Set (Equiv.Perm (Fin 3))) (r s : ℕ),
      X.Finite ∧ X ⊆ (Set.univ : Set (Equiv.Perm (Fin 3))) ^ 4 ∧ r ≤ 0 ∧ s ≤ 0 ∧
      IsCosetNilprogressionInNormalForm P r s 1 ∧
      P ⊆ (Set.univ : Set (Equiv.Perm (Fin 3))) ^ 4 ∧ (X.ncard : ℝ) ≤ 1 ∧
      (Set.univ : Set (Equiv.Perm (Fin 3))) ⊆ X * P :=
  exists_cosetNilprogression_of_isApproximateSubgroup_one Set.finite_univ
    (isApproximateSubgroup_one.mpr ⟨⊤, Subgroup.coe_top⟩)

/-- Sharpness witness setup: `Set.univ` in `FreeGroup (Fin 2)` is a $1$-approximate subgroup (so
it satisfies every Breuillard–Green–Tao hypothesis except finiteness). -/
theorem isApproximateSubgroup_univ_freeGroup_fin_two :
    IsApproximateSubgroup 1 (Set.univ : Set (FreeGroup (Fin 2))) :=
  isApproximateSubgroup_one.mpr ⟨⊤, Subgroup.coe_top⟩

/-- Hypothesis-sharpness counterexample (dropping `A.Finite` for coset nilprogression covers):
the $1$-approximate subgroup `Set.univ` in `FreeGroup (Fin 2)` cannot be covered by finitely many
left translates of any coset nilprogression in normal form. -/
theorem not_exists_cosetNilprogression_cover_univ_freeGroup_fin_two (Ccov Cnf : ℝ) (r s : ℕ) :
    ¬ ∃ (X P : Set (FreeGroup (Fin 2))),
      X.Finite ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
      (X.ncard : ℝ) ≤ Ccov ∧ Set.univ ⊆ X * P := by
  rintro ⟨X, P, hXfin, hP, -, hcov⟩
  have : Finite (FreeGroup (Fin 2)) :=
    Set.finite_univ_iff.mp ((hXfin.mul hP.finite).subset hcov)
  exact not_isVirtuallyNilpotent_freeGroup_fin_two ⟨⊥, inferInstance, inferInstance⟩

/-- Hypothesis-sharpness counterexample (dropping `A.Finite` for virtually nilpotent envelopes):
the $1$-approximate subgroup `Set.univ` in `FreeGroup (Fin 2)` admits no virtually nilpotent
$(r, s, M)$-envelope for any $r, s \in \mathbb{N}$ and $M \in \mathbb{R}$. -/
theorem not_exists_isVirtuallyNilpotentEnvelope_univ_freeGroup_fin_two (r s : ℕ) (M : ℝ) :
    ¬ ∃ (G₀ : Subgroup (FreeGroup (Fin 2))) (H : Subgroup G₀) (_ : H.Normal),
      IsVirtuallyNilpotentEnvelope Set.univ G₀ H r s M := by
  rintro ⟨G₀, H, hHnorm, henv⟩
  obtain ⟨-, hHfin, -, -, hnil, ⟨Z, hZfin, -, -, hZcov⟩⟩ :=
    (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv
  have huniv : (Set.univ : Set (FreeGroup (Fin 2) ⧸ G₀)) ⊆ QuotientGroup.mk '' Z := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rcases Set.mem_mul.mp (hZcov (Set.mem_univ g)) with ⟨z, hz, g₀, hg₀, rfl⟩
    exact ⟨z, hz, QuotientGroup.eq.mpr (by simpa using G₀.inv_mem hg₀)⟩
  have : Finite (FreeGroup (Fin 2) ⧸ G₀) :=
    Set.finite_univ_iff.mp ((hZfin.image QuotientGroup.mk).subset huniv)
  have : G₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨Γ, hΓfi, hΓnil⟩ := exists_finiteIndex_isNilpotentOfStep_of_quotient G₀ H hHfin hnil
  exact not_isVirtuallyNilpotent_freeGroup_fin_two
    ((isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mpr ⟨Γ, s + 1, hΓfi, hΓnil⟩)

/-- Hypothesis-sharpness counterexample (dropping `IsApproximateSubgroup K A`): for every choice
of uniform constants $C_{\mathrm{cov}}, C_{\mathrm{nf}} \in \mathbb{R}$ and $R, S \in \mathbb{N}$,
there exists a finite symmetric subset $A \subseteq \mathrm{FreeGroup}(\mathrm{Fin}\ 2)$
containing $1$ that admits no bounded left-translate cover $A \subseteq X \cdot P$ with
$|X| \le C_{\mathrm{cov}}$ by a normal-form coset nilprogression $P \subseteq A^4$ of rank
$r \le R$ and step $s \le S$. -/
theorem exists_finite_symm_not_covered_by_cosetNilprogression_freeGroup_fin_two
    (Ccov Cnf : ℝ) (R S : ℕ) :
    ∃ A : Set (FreeGroup (Fin 2)),
      A.Finite ∧ (1 : FreeGroup (Fin 2)) ∈ A ∧ A⁻¹ = A ∧
      ¬ ∃ (X P : Set (FreeGroup (Fin 2))) (r s : ℕ),
        X.Finite ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
        P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ A ⊆ X * P := by
  obtain ⟨n, hn⟩ := exists_nat_ge Ccov
  refine ⟨freeGroupFin2SymmGenSet ^ n,
    cayleyBall_def freeGroupFin2SymmGenSet n ▸
      finite_cayleyBall isFiniteSymmGenSet_freeGroupFin2SymmGenSet.finite n,
    Set.one_mem_pow one_mem_freeGroupFin2SymmGenSet,
    by rw [← inv_pow, inv_freeGroupFin2SymmGenSet], ?_⟩
  rintro ⟨X, P, r, s, hXfin, -, -, hP, hPA4, hXcard, hcov⟩
  obtain ⟨G₀, H, hHnorm, henv⟩ :=
    exists_isVirtuallyNilpotentEnvelope_of_isCosetNilprogressionInNormalForm hXfin hXcard hP hPA4
      hcov
  obtain ⟨-, hHfin, -, -, hnil, ⟨Z, hZfin, -, hZM, hZcov⟩⟩ :=
    (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv
  have hZn : Z.ncard ≤ n := Nat.cast_le.mp (hZM.trans hn)
  have : G₀.FiniteIndex :=
    finiteIndex_of_pow_subset_mul isFiniteSymmGenSet_freeGroupFin2SymmGenSet G₀ hZfin hZn hZcov
  obtain ⟨Γ, hΓfi, hΓnil⟩ := exists_finiteIndex_isNilpotentOfStep_of_quotient G₀ H hHfin hnil
  exact not_isVirtuallyNilpotent_freeGroup_fin_two
    ((isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mpr ⟨Γ, s + 1, hΓfi, hΓnil⟩)

end BaseCasesAndSharpness

/-! ### Breuillard–Green–Tao Structure Theorem and Unconditional Corollaries -/

section CanonicalStructureTheorem

/-- **Breuillard–Green–Tao Structure Theorem for Finite Approximate Groups** (Breuillard–Green–Tao
2012, *Publ. Math. IHES* 116, Theorem 1.6, Theorem 2.10, and Corollary 11.2): for every real
parameter $K \ge 1$, there exist uniform constants $C_{\mathrm{cov}} \ge 1$,
$C_{\mathrm{nf}} \ge 1$, and $R, S \in \mathbb{N}$ depending only on $K$ with
$S \le 6 \lfloor \log_2 K \rfloor + 6$ such that every finite $K$-approximate subgroup
$A \subseteq G$ in universe `u` is covered by at most $C_{\mathrm{cov}}$ left translates
$X \subseteq A^4$ of a coset nilprogression $P \subseteq A^4$ of rank $r \le R$ and step
$s \le S$ in $C_{\mathrm{nf}}$-normal form. -/
theorem breuillardGreenTao_cosetNilprogression.{u} {K : ℝ} (hK : 1 ≤ K) :
    ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
      (S : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
      ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
        ∃ (X P : Set G) (r s : ℕ),
          X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
          P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ A ⊆ X * P :=
  breuillardGreenTao_cosetNilprogression_proof.{u} hK

/-- The Breuillard–Green–Tao coset nilprogression property
(`Group.BreuillardGreenTaoCosetNilprogression`) in every universe `u`. -/
theorem breuillardGreenTaoCosetNilprogression.{u} : BreuillardGreenTaoCosetNilprogression.{u} :=
  breuillardGreenTaoCosetNilprogression_iff.mpr fun {_} hK ↦
    breuillardGreenTao_cosetNilprogression.{u} hK

/-- The Breuillard–Green–Tao virtually nilpotent envelope property
(`Group.BreuillardGreenTaoVirtualNilpotentEnvelope`) in every universe `u`, with step bound
$s \le 6 \lfloor \log_2 K \rfloor + 6$. -/
theorem breuillardGreenTaoVirtualNilpotentEnvelope.{u} :
    BreuillardGreenTaoVirtualNilpotentEnvelope.{u} :=
  breuillardGreenTaoVirtualNilpotentEnvelope_of_cosetNilprogression
    breuillardGreenTaoCosetNilprogression.{u}

/-- **Nonabelian Small-Tripling Structure Theorem**: for every real parameter $K \ge 1$, there
exist uniform constants $C_{\mathrm{cov}} \ge 1$, $C_{\mathrm{nf}} \ge 1$, and $R, S \in \mathbb{N}$
depending only on $K$ such that for every group $G$ in universe `u` and every finite symmetric
subset $B \subseteq G$ with $1 \in B$ and $|B^3| \le K |B|$, there exist a finite translate set
$X \subseteq B^8$ with $|X| \le C_{\mathrm{cov}}$ and a coset nilprogression $P \subseteq B^8$ of
rank $r \le R$ and step $s \le S$ in $C_{\mathrm{nf}}$-normal form satisfying
$B \subseteq X \cdot P$. -/
theorem exists_cosetNilprogression_of_small_tripling.{u} {K : ℝ} (hK : 1 ≤ K) :
    ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
      ∀ (G : Type u) [Group G] (B : Set G),
        B.Finite → (1 : G) ∈ B → B⁻¹ = B → ((B ^ 3).ncard : ℝ) ≤ K * (B.ncard : ℝ) →
        ∃ (X P : Set G) (r s : ℕ),
          X.Finite ∧ X ⊆ B ^ 8 ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
          P ⊆ B ^ 8 ∧ (X.ncard : ℝ) ≤ Ccov ∧ B ⊆ X * P :=
  exists_cosetNilprogression_tripling_of_breuillardGreenTaoCosetNilprogression.{u}
    breuillardGreenTaoCosetNilprogression.{u} hK

/-- **Quantitative Gromov Polynomial Growth Theorem**: if $G$ is generated by a finite symmetric
subset $S \subseteq G$ containing $1$ with $\gamma_{G, S}(m) = |S^m| \le C m^d$ for all $m \ge 1$
($d \ge 0$), then $G$ contains a finite-index subgroup $\Gamma \le G$ that is nilpotent of step at
most $s + 1$ with $s \le 6 \lfloor \log_2 ((3^{d+1})^3) \rfloor + 6$. -/
theorem exists_nilpotent_finiteIndex_of_cayleyGrowth_le.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {C d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ m : ℕ, 1 ≤ m → (cayleyGrowth S m : ℝ) ≤ C * (m : ℝ) ^ d) :
    ∃ (Γ : Subgroup G) (s : ℕ),
      Γ.FiniteIndex ∧ IsNilpotentOfStep Γ (s + 1) ∧
      (s : ℤ) ≤ 6 * ⌊Real.logb 2 (((3 : ℝ) ^ (d + 1)) ^ 3)⌋ + 6 :=
  exists_nilpotent_finiteIndex_of_breuillardGreenTaoVirtualNilpotentEnvelope.{u}
    breuillardGreenTaoVirtualNilpotentEnvelope.{u} hS hd hbound

/-- **Gromov's Polynomial Growth Theorem** (via Breuillard–Green–Tao): every group $G$ generated by
a finite symmetric subset $S \subseteq G$ containing $1$ of polynomial growth
(`Group.HasPolynomialGrowthSet S`) is virtually nilpotent (`Group.IsVirtuallyNilpotent G`). -/
theorem isVirtuallyNilpotent_of_hasPolynomialGrowthSet.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    IsVirtuallyNilpotent G :=
  isVirtuallyNilpotent_of_breuillardGreenTaoVirtualNilpotentEnvelope.{u}
    breuillardGreenTaoVirtualNilpotentEnvelope.{u} hS hpoly

end CanonicalStructureTheorem
end Group

end
