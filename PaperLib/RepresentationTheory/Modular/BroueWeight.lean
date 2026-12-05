module

public import PaperLib.RepresentationTheory.Modular.PPermutation.Basic
public import PaperLib.RepresentationTheory.Modular.PPermutation.TorsionSupport

/-!
# Broué Weight Pairs, Weyl Direct-Summand Descent, and Broué–Brauer Vertices

This module develops Broué weight pairs $(P, s)$ and their diagonal $G$-conjugacy orbits, proves
Broué's bijections between trace-saturated normalizer Brauer weights $(P, U)$ and Weyl-invariant
Brauer-quotient weights $(P, V)$ together with the induced bijection on $G$-conjugacy quotient
sets, establishes $p$-permutation descent from $M$ to $M(P)$ and to Weyl direct-summand Brauer
weights over $W_G(P) = N_G(P)/P$ in characteristic $p$, and proves conjugation invariance and
existence of Broué–Brauer vertices for nonzero $G$-equivariant endomorphisms alongside the
$\mathfrak{S}_2$ counterexample separating Weyl-invariant weights from Weyl direct-summand
weights. All results are formalized under standard Lean axioms.

## Main declarations

- `MulAction.BrouePair`, `MulAction.IsBroueConjugate`, `MulAction.brouePairSetoid`,
  `MulAction.BrauerWeightPair`, `MulAction.IsNormalizerBrauerWeight`,
  `MulAction.IsTraceSaturatedBrauerWeight`, `MulAction.IsWeylBrauerWeight`,
  `MulAction.IsWeylDirectSummand`, `MulAction.IsWeylSummandBrauerWeight`,
  `MulAction.brauerWeightConj`, `MulAction.IsBrauerWeightConjugate`,
  `MulAction.IsBroueBrauerVertex`.
- `MulAction.toBrauerWeightPair`, `MulAction.ofBrauerWeightPair`,
  `MulAction.traceSaturatedEquivWeylBrauerWeight`,
  `MulAction.traceSaturatedClassEquivWeylBrauerClass`,
  `MulAction.IsPPermutationModule.intrinsicBrauerQuotient_weylGroup`,
  `MulAction.IsWeylSummandBrauerWeight.isPPermutationModule_summand`,
  `MulAction.IsBroueBrauerVertex.conj_smul`, `MulAction.exists_isBroueBrauerVertex_of_ne_zero`,
  `MulAction.exists_isWeylBrauerWeight_not_isWeylSummandBrauerWeight_perm_fin_two`.
-/


@[expose] public section
open scoped Pointwise

namespace MulAction

section BrouePairsAndConjugacy
/-- Broué pair $(P, s)$ consisting of a subgroup $P \le G$ and a source label $s \in S$. -/
@[ext]
structure BrouePair (G : Type*) [Group G] (S : Type*) where
  /-- The defect or vertex subgroup $P \le G$. -/
  subgroup : Subgroup G
  /-- The source label $s \in S$. -/
  label : S

namespace BrouePair
variable {G S : Type*} [Group G]
/-- Canonical equivalence between `MulAction.BrouePair` and $\mathrm{Subgroup}(G) \times S$. -/
def equivProd : BrouePair G S ≃ Subgroup G × S :=
  ⟨fun w ↦ (w.subgroup, w.label), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

@[simp, grind =] lemma equivProd_apply (w : BrouePair G S) :
    equivProd w = (w.subgroup, w.label) := rfl

@[simp, grind =] lemma equivProd_symm_apply (p : Subgroup G × S) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Diagonal action $g \cdot (P, s) = (g P g^{-1}, g \cdot s)$ on `MulAction.BrouePair`. -/
instance instSMul [SMul G S] : SMul G (BrouePair G S) where
  smul g w := ⟨MulAut.conj g • w.subgroup, g • w.label⟩

@[simp, grind =] lemma smul_subgroup [SMul G S] (g : G) (w : BrouePair G S) :
    (g • w).subgroup = MulAut.conj g • w.subgroup := rfl

@[simp, grind =] lemma smul_label [SMul G S] (g : G) (w : BrouePair G S) :
    (g • w).label = g • w.label := rfl

/-- Diagonal `MulAction` of $G$ on `MulAction.BrouePair G S`. -/
instance instMulAction [MulAction G S] : MulAction G (BrouePair G S) where
  one_smul w := BrouePair.ext (by simp) (one_smul G w.label)
  mul_smul g₁ g₂ w := BrouePair.ext (by rw [smul_subgroup, smul_subgroup, smul_subgroup,
    map_mul, mul_smul]) (mul_smul g₁ g₂ w.label)
end BrouePair

section Conjugacy
variable {G S : Type*} [Group G] [MulAction G S]
/-- Two Broué pairs $(P_1, s_1), (P_2, s_2)$ are Broué $G$-conjugate if $(P_2, s_2) = g \cdot
(P_1, s_1)$ for some $g \in G$. -/
def IsBroueConjugate (w₁ w₂ : BrouePair G S) : Prop := ∃ g : G, g • w₁ = w₂

@[simp, grind =] lemma isBroueConjugate_iff (w₁ w₂ : BrouePair G S) :
    IsBroueConjugate w₁ w₂ ↔ ∃ g : G, g • w₁ = w₂ := Iff.rfl

/-- Componentwise characterization of Broué $G$-conjugacy on `MulAction.BrouePair`. -/
theorem isBroueConjugate_iff_components (w₁ w₂ : BrouePair G S) :
    IsBroueConjugate w₁ w₂ ↔ ∃ g : G, MulAut.conj g • w₁.subgroup = w₂.subgroup ∧
      g • w₁.label = w₂.label :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg BrouePair.subgroup hg, congrArg BrouePair.label hg⟩,
    fun ⟨g, hP, hs⟩ ↦ ⟨g, BrouePair.ext hP hs⟩⟩

/-- Reflexivity of `MulAction.IsBroueConjugate`. -/
theorem IsBroueConjugate.refl (w : BrouePair G S) : IsBroueConjugate w w := ⟨1, one_smul G w⟩

/-- Symmetry of `MulAction.IsBroueConjugate`. -/
theorem IsBroueConjugate.symm {w₁ w₂ : BrouePair G S} (h : IsBroueConjugate w₁ w₂) :
    IsBroueConjugate w₂ w₁ := let ⟨g, hg⟩ := h; ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- Transitivity of `MulAction.IsBroueConjugate`. -/
theorem IsBroueConjugate.trans {w₁ w₂ w₃ : BrouePair G S} (h₁₂ : IsBroueConjugate w₁ w₂)
    (h₂₃ : IsBroueConjugate w₂ w₃) : IsBroueConjugate w₁ w₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩; rcases h₂₃ with ⟨g₂, rfl⟩; exact ⟨g₂ * g₁, mul_smul g₂ g₁ w₁⟩

variable (G S) in
/-- Equivalence setoid of Broué $G$-conjugacy on `MulAction.BrouePair`. -/
def brouePairSetoid : Setoid (BrouePair G S) where
  r := IsBroueConjugate
  iseqv := ⟨IsBroueConjugate.refl, IsBroueConjugate.symm, IsBroueConjugate.trans⟩

@[simp, grind =] lemma mem_orbit_brouePair_iff (w₁ w₂ : BrouePair G S) :
    w₂ ∈ orbit G w₁ ↔ IsBroueConjugate w₁ w₂ := Iff.rfl

/-- Over a nontrivial group $G$, $(\bot, s_1)$ and $(\top, s_2)$ are never Broué $G$-conjugate. -/
theorem not_isBroueConjugate_bot_top [Nontrivial G] (s₁ s₂ : S) :
    ¬ IsBroueConjugate (⟨⊥, s₁⟩ : BrouePair G S) ⟨⊤, s₂⟩ :=
  fun ⟨g, hg⟩ ↦ Subgroup.not_isConjugate_bot_top ⟨g, congrArg BrouePair.subgroup hg⟩
end Conjugacy

section PermFinThreePairWitness
private lemma conj_swap_one_two_smul_zpowers_swap_zero_one :
    MulAut.conj (Equiv.swap (1 : Fin 3) 2) • Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) := by
  rw [Subgroup.pointwise_smul_def]
  exact (MonoidHom.map_zpowers (MulAut.conj (Equiv.swap (1 : Fin 3) 2)).toMonoidHom _).trans
    (congrArg Subgroup.zpowers (by decide))

private lemma zpowers_swap_zero_one_ne_zpowers_swap_zero_two :
    Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≠ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) := by
  intro h
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) :=
    h ▸ Subgroup.mem_zpowers _
  have hle : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) ≤
      stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) := by
    rw [Subgroup.zpowers_le, mem_stabilizer_iff]; decide
  exact absurd (mem_stabilizer_iff.mp (hle hmem)) (by decide)

/-- Distinct Broué $G$-conjugate pairs exist on $\mathfrak{S}_3$ acting on $\mathrm{Fin}\,3$. -/
theorem exists_ne_isBroueConjugate_perm_fin_three :
    ∃ w₁ w₂ : BrouePair (Equiv.Perm (Fin 3)) (Fin 3), w₁ ≠ w₂ ∧ IsBroueConjugate w₁ w₂ :=
  ⟨⟨Subgroup.zpowers (Equiv.swap 0 1), 2⟩, ⟨Subgroup.zpowers (Equiv.swap 0 2), 1⟩,
    fun h ↦ zpowers_swap_zero_one_ne_zpowers_swap_zero_two (congrArg BrouePair.subgroup h),
    ⟨Equiv.swap 1 2, BrouePair.ext conj_swap_one_two_smul_zpowers_swap_zero_one (by decide)⟩⟩
end PermFinThreePairWitness
end BrouePairsAndConjugacy

section BroueWeightCorrespondence
/-- Dependent Brauer-quotient pair $(P, V)$ with $P \le G$ and $V \le M(P)$. -/
@[ext]
structure BrauerWeightPair (R G : Type*) [CommRing R] [Group G] [Finite G] (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] where
  /-- The defect or vertex subgroup $P \le G$. -/
  subgroup : Subgroup G
  /-- The submodule $V \le M(P)$ inside `IntrinsicBrauerQuotient R M subgroup`. -/
  summand : Submodule R (IntrinsicBrauerQuotient R M subgroup)

section CorrespondenceAndSummands
variable {R G M : Type*} [CommRing R] [Group G] [Finite G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]
/-- Normalizer Brauer weight $(P, U)$ at $p$: $p$ is prime, $P$ is a $p$-subgroup, $U \le M^P$,
$U \not\le M_{<P}^P$, and $U$ is $N_G(P)$-invariant. -/
def IsNormalizerBrauerWeight (p : ℕ) (w : BrouePair G (Submodule R M)) : Prop :=
  p.Prime ∧ IsPGroup p w.subgroup ∧ w.label ≤ fixedPointsSubmodule R M w.subgroup ∧
    ¬ (w.label ≤ relativeTraceSumSubmodule R M w.subgroup) ∧
    ∀ n : Subgroup.normalizer (w.subgroup : Set G), (n : G) • w.label ≤ w.label

@[simp, grind =] lemma isNormalizerBrauerWeight_iff (p : ℕ) (w : BrouePair G (Submodule R M)) :
    IsNormalizerBrauerWeight p w ↔
      p.Prime ∧ IsPGroup p w.subgroup ∧ w.label ≤ fixedPointsSubmodule R M w.subgroup ∧
        ¬ (w.label ≤ relativeTraceSumSubmodule R M w.subgroup) ∧
        ∀ n : Subgroup.normalizer (w.subgroup : Set G), (n : G) • w.label ≤ w.label := Iff.rfl

/-- Trace-saturated normalizer Brauer weight $(P, U)$ at $p$: $p$ is prime, $P$ is a $p$-subgroup,
$M_{<P}^P \le U \le M^P$, $U \not\le M_{<P}^P$, and $U$ is $N_G(P)$-invariant. -/
def IsTraceSaturatedBrauerWeight (p : ℕ) (w : BrouePair G (Submodule R M)) : Prop :=
  IsNormalizerBrauerWeight p w ∧ relativeTraceSumSubmodule R M w.subgroup ≤ w.label

@[simp, grind =] lemma isTraceSaturatedBrauerWeight_iff (p : ℕ) (w : BrouePair G (Submodule R M)) :
    IsTraceSaturatedBrauerWeight p w ↔
      IsNormalizerBrauerWeight p w ∧ relativeTraceSumSubmodule R M w.subgroup ≤ w.label := Iff.rfl

/-- Every trace-saturated normalizer Brauer weight has trace-saturated $P$-fixed label. -/
theorem IsTraceSaturatedBrauerWeight.isTraceSaturatedFixedSubmodule {p : ℕ}
    {w : BrouePair G (Submodule R M)} (hw : IsTraceSaturatedBrauerWeight p w) :
    IsTraceSaturatedFixedSubmodule R M w.subgroup w.label :=
  isTraceSaturatedFixedSubmodule_iff _ _ |>.mpr ⟨hw.2, hw.1.2.2.1⟩

/-- Diagonal $G$-conjugation preserves `MulAction.IsNormalizerBrauerWeight`. -/
theorem IsNormalizerBrauerWeight.smul {p : ℕ} {w : BrouePair G (Submodule R M)}
    (hw : IsNormalizerBrauerWeight p w) (g : G) : IsNormalizerBrauerWeight p (g • w) := by
  rcases w with ⟨P, U⟩
  rcases hw with ⟨hp, hP, hfix, hnot, hnorm⟩
  refine ⟨hp, by
    change IsPGroup p ↥(MulAut.conj g • P); rw [Subgroup.pointwise_smul_def]; exact hP.map _,
    ?_, fun hle ↦ hnot ?_, fun n ↦ ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; exact conj_smul_mem_fixedPointsSubmodule g P ⟨m, hfix hm⟩
  · intro m hm
    have hgm : g • m ∈ relativeTraceSumSubmodule R M (MulAut.conj g • P) :=
      hle (Submodule.smul_mem_pointwise_smul m g U hm)
    rw [← smul_relativeTraceSumSubmodule] at hgm; rcases hgm with ⟨y, hy, hy_eq⟩
    have hgy : g • y = g • m := hy_eq
    have hmy : m = y := by rw [← inv_smul_smul g m, ← hgy, inv_smul_smul]
    rwa [hmy]
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    let n₀ : Subgroup.normalizer (P : Set G) := (P.normalizerEquivMap (MulAut.conj g)).symm
      (MulEquiv.subgroupCongr (by rw [BrouePair.smul_subgroup, Subgroup.pointwise_smul_def]; rfl) n)
    have hn₀ : (n₀ : G) = g⁻¹ * (n : G) * g := by
      change (MulAut.conj g).symm (n : G) = _; simp
    have hmem := hnorm n₀ (Submodule.smul_mem_pointwise_smul m (n₀ : G) U hm)
    have hmul : (n : G) • (g • m) = g • ((n₀ : G) • m) := by simp [hn₀, mul_smul]
    change (n : G) • (g • m) ∈ g • U; rw [hmul]
    exact Submodule.smul_mem_pointwise_smul _ g U hmem

/-- Diagonal $G$-conjugation preserves `MulAction.IsTraceSaturatedBrauerWeight`. -/
theorem IsTraceSaturatedBrauerWeight.smul {p : ℕ} {w : BrouePair G (Submodule R M)}
    (hw : IsTraceSaturatedBrauerWeight p w) (g : G) : IsTraceSaturatedBrauerWeight p (g • w) := by
  rcases w with ⟨P, U⟩; refine ⟨hw.1.smul g, ?_⟩
  change relativeTraceSumSubmodule R M (MulAut.conj g • P) ≤ g • U
  rw [← smul_relativeTraceSumSubmodule]; exact Submodule.map_mono hw.2

/-- On a nontrivial module $M$, $(\bot, M^\bot)$ is a trace-saturated Brauer weight at prime $p$. -/
theorem isTraceSaturatedBrauerWeight_bot_top [Nontrivial M] {p : ℕ} (hp : p.Prime) :
    IsTraceSaturatedBrauerWeight (R := R) (G := G) (M := M) p
      ⟨⊥, fixedPointsSubmodule R M (⊥ : Subgroup G)⟩ := by
  refine ⟨⟨hp, IsPGroup.of_bot, le_rfl, fun hle ↦ ?_, fun _ x _ ↦ by simp⟩, by
    rw [relativeTraceSumSubmodule_bot]; exact bot_le⟩
  rw [relativeTraceSumSubmodule_bot] at hle; obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm ((Submodule.mem_bot R).mp (hle (by simp)))

/-- No pair $(P, \bot)$ with zero submodule label is a trace-saturated Brauer weight. -/
theorem not_isTraceSaturatedBrauerWeight_bot_label (p : ℕ) (P : Subgroup G) :
    ¬ IsTraceSaturatedBrauerWeight (R := R) (M := M) p ⟨P, ⊥⟩ :=
  fun h ↦ h.1.2.2.2.1 bot_le

/-- Weyl-invariant Brauer-quotient weight $(P, V)$ at $p$: $p$ is prime, $P$ is a $p$-subgroup,
$V \neq \bot$, and $w \cdot V \le V$ for all $w \in W_G(P)$. -/
def IsWeylBrauerWeight (p : ℕ) (w : BrauerWeightPair R G M) : Prop :=
  p.Prime ∧ IsPGroup p w.subgroup ∧ w.summand ≠ ⊥ ∧
    ∀ q : w.subgroup.WeylGroup, q • w.summand ≤ w.summand

@[simp, grind =] lemma isWeylBrauerWeight_iff (p : ℕ) (w : BrauerWeightPair R G M) :
    IsWeylBrauerWeight p w ↔ p.Prime ∧ IsPGroup p w.subgroup ∧ w.summand ≠ ⊥ ∧
      ∀ q : w.subgroup.WeylGroup, q • w.summand ≤ w.summand := Iff.rfl

/-- Projection $(P, U) \mapsto (P, \overline{U}(P))$ to `MulAction.BrauerWeightPair`. -/
noncomputable def toBrauerWeightPair (w : BrouePair G (Submodule R M)) : BrauerWeightPair R G M :=
  ⟨w.subgroup, brauerQuotientSubmodule R M w.subgroup w.label⟩

@[simp, grind =] lemma toBrauerWeightPair_subgroup (w : BrouePair G (Submodule R M)) :
    (toBrauerWeightPair w).subgroup = w.subgroup := rfl

@[simp, grind =] lemma toBrauerWeightPair_summand (w : BrouePair G (Submodule R M)) :
    (toBrauerWeightPair w).summand = brauerQuotientSubmodule R M w.subgroup w.label := rfl

/-- Lift $(P, V) \mapsto (P, \widetilde{V})$ to `MulAction.BrouePair`. -/
noncomputable def ofBrauerWeightPair (w : BrauerWeightPair R G M) : BrouePair G (Submodule R M) :=
  ⟨w.subgroup, brauerQuotientSubmoduleLift R M w.subgroup w.summand⟩

@[simp, grind =] lemma ofBrauerWeightPair_subgroup (w : BrauerWeightPair R G M) :
    (ofBrauerWeightPair w).subgroup = w.subgroup := rfl

@[simp, grind =] lemma ofBrauerWeightPair_label (w : BrauerWeightPair R G M) :
    (ofBrauerWeightPair w).label = brauerQuotientSubmoduleLift R M w.subgroup w.summand := rfl

/-- Projecting a trace-saturated normalizer Brauer weight yields a Weyl Brauer-quotient weight. -/
theorem IsTraceSaturatedBrauerWeight.toBrauerWeightPair {p : ℕ}
    {w : BrouePair G (Submodule R M)} (hw : IsTraceSaturatedBrauerWeight p w) :
    IsWeylBrauerWeight p (MulAction.toBrauerWeightPair w) :=
  ⟨hw.1.1, hw.1.2.1, (brauerQuotientSubmodule_eq_bot_iff w.subgroup hw.1.2.2.1).not.mpr
    hw.1.2.2.2.1, (isWeylInvariant_brauerQuotientSubmodule_iff w.subgroup
      hw.isTraceSaturatedFixedSubmodule).mpr hw.1.2.2.2.2⟩

/-- Lifting a Weyl Brauer-quotient weight yields a trace-saturated normalizer Brauer weight. -/
theorem IsWeylBrauerWeight.ofBrauerWeightPair {p : ℕ} {w : BrauerWeightPair R G M}
    (hw : IsWeylBrauerWeight p w) :
    IsTraceSaturatedBrauerWeight p (MulAction.ofBrauerWeightPair w) := by
  refine ⟨⟨hw.1, hw.2.1, brauerQuotientSubmoduleLift_le_fixedPointsSubmodule w.subgroup w.summand,
    fun hle ↦ hw.2.2.1 ?_, (isNormalizerInvariant_brauerQuotientSubmoduleLift_iff w.subgroup
      w.summand).mpr hw.2.2.2⟩,
    relativeTraceSumSubmodule_le_brauerQuotientSubmoduleLift w.subgroup w.summand⟩
  rw [← brauerQuotientSubmodule_brauerQuotientSubmoduleLift w.subgroup w.summand,
    (brauerQuotientSubmodule_eq_bot_iff w.subgroup
      (brauerQuotientSubmoduleLift_le_fixedPointsSubmodule w.subgroup w.summand)).mpr hle]

/-- Lifting after projecting recovers any trace-saturated normalizer Brauer weight. -/
theorem ofBrauerWeightPair_toBrauerWeightPair {p : ℕ} {w : BrouePair G (Submodule R M)}
    (hw : IsTraceSaturatedBrauerWeight p w) :
    ofBrauerWeightPair (toBrauerWeightPair w) = w :=
  BrouePair.ext rfl (brauerQuotientSubmoduleLift_brauerQuotientSubmodule w.subgroup hw.1.2.2.1 hw.2)

/-- Canonical bijection between trace-saturated normalizer Brauer weights and Weyl-invariant
Brauer-quotient weights at $p$. -/
noncomputable def traceSaturatedEquivWeylBrauerWeight (p : ℕ) :
    {w : BrouePair G (Submodule R M) // IsTraceSaturatedBrauerWeight p w} ≃
      {w : BrauerWeightPair R G M // IsWeylBrauerWeight p w} where
  toFun w := ⟨toBrauerWeightPair w.1, w.2.toBrauerWeightPair⟩
  invFun w := ⟨ofBrauerWeightPair w.1, w.2.ofBrauerWeightPair⟩
  left_inv w := Subtype.ext (ofBrauerWeightPair_toBrauerWeightPair w.2)
  right_inv := fun ⟨⟨P, V⟩, _⟩ ↦ Subtype.ext (congrArg (BrauerWeightPair.mk P)
    (brauerQuotientSubmodule_brauerQuotientSubmoduleLift P V))

@[simp, grind =] lemma traceSaturatedEquivWeylBrauerWeight_apply_coe (p : ℕ)
    (w : {w : BrouePair G (Submodule R M) // IsTraceSaturatedBrauerWeight p w}) :
    (traceSaturatedEquivWeylBrauerWeight p w : BrauerWeightPair R G M) =
      toBrauerWeightPair w.1 := rfl

@[simp, grind =] lemma traceSaturatedEquivWeylBrauerWeight_symm_apply_coe (p : ℕ)
    (w : {w : BrauerWeightPair R G M // IsWeylBrauerWeight p w}) :
    ((traceSaturatedEquivWeylBrauerWeight p).symm w : BrouePair G (Submodule R M)) =
      ofBrauerWeightPair w.1 := rfl

/-- Intrinsic $G$-conjugation action $(P, V) \mapsto (g P g^{-1}, c_{g, P}(V))$ on
`MulAction.BrauerWeightPair`. -/
noncomputable def brauerWeightConj (g : G) (w : BrauerWeightPair R G M) : BrauerWeightPair R G M :=
  ⟨MulAut.conj g • w.subgroup,
    w.summand.map (brauerQuotientConjLinearEquiv R M w.subgroup g).toLinearMap⟩

@[simp, grind =] lemma brauerWeightConj_subgroup (g : G) (w : BrauerWeightPair R G M) :
    (brauerWeightConj g w).subgroup = MulAut.conj g • w.subgroup := rfl

@[simp, grind =] lemma brauerWeightConj_summand (g : G) (w : BrauerWeightPair R G M) :
    (brauerWeightConj g w).summand =
      w.summand.map (brauerQuotientConjLinearEquiv R M w.subgroup g).toLinearMap := rfl

/-- Two dependent Brauer-quotient pairs $(P_1, V_1), (P_2, V_2)$ are intrinsically conjugate at
$g \in G$ if `MulAction.brauerWeightConj` sends $(P_1, V_1)$ to $(P_2, V_2)$. -/
def IsBrauerWeightConjugateAt (g : G) (w₁ w₂ : BrauerWeightPair R G M) : Prop :=
  brauerWeightConj g w₁ = w₂

@[simp, grind =] lemma isBrauerWeightConjugateAt_iff (g : G) (w₁ w₂ : BrauerWeightPair R G M) :
    IsBrauerWeightConjugateAt g w₁ w₂ ↔ brauerWeightConj g w₁ = w₂ := Iff.rfl

/-- Two dependent Brauer-quotient pairs are intrinsically $G$-conjugate if they are conjugate at
some $g \in G$. -/
def IsBrauerWeightConjugate (w₁ w₂ : BrauerWeightPair R G M) : Prop :=
  ∃ g : G, IsBrauerWeightConjugateAt g w₁ w₂

@[simp, grind =] lemma isBrauerWeightConjugate_iff (w₁ w₂ : BrauerWeightPair R G M) :
    IsBrauerWeightConjugate w₁ w₂ ↔ ∃ g : G, brauerWeightConj g w₁ = w₂ := Iff.rfl

/-- Lifting intertwines intrinsic $G$-conjugation with diagonal Broué $G$-action. -/
@[simp, grind =] theorem ofBrauerWeightPair_brauerWeightConj (g : G) (w : BrauerWeightPair R G M) :
    ofBrauerWeightPair (brauerWeightConj g w) = g • ofBrauerWeightPair w :=
  BrouePair.ext rfl (brauerQuotientSubmoduleLift_map_brauerQuotientConjLinearEquiv
    w.subgroup g w.summand)

/-- Lifting `MulAction.ofBrauerWeightPair` is injective on dependent Brauer weight pairs. -/
theorem ofBrauerWeightPair_injective :
    Function.Injective (ofBrauerWeightPair (R := R) (G := G) (M := M)) := by
  rintro ⟨P₁, V₁⟩ ⟨P₂, V₂⟩ h
  cases congrArg BrouePair.subgroup h
  have hL : brauerQuotientSubmoduleLift R M P₁ V₁ = brauerQuotientSubmoduleLift R M P₁ V₂ :=
    congrArg BrouePair.label h
  have hV : V₁ = V₂ := by
    rw [← brauerQuotientSubmodule_brauerQuotientSubmoduleLift P₁ V₁,
      ← brauerQuotientSubmodule_brauerQuotientSubmoduleLift P₁ V₂, hL]
  subst hV; rfl

/-- Intrinsic $g$-conjugacy of Brauer weight pairs is equivalent to Broué $g$-action after lift. -/
theorem isBrauerWeightConjugateAt_iff_ofBrauerWeightPair (g : G)
    (w₁ w₂ : BrauerWeightPair R G M) :
    IsBrauerWeightConjugateAt g w₁ w₂ ↔ g • ofBrauerWeightPair w₁ = ofBrauerWeightPair w₂ := by
  rw [isBrauerWeightConjugateAt_iff, ← ofBrauerWeightPair_injective.eq_iff,
    ofBrauerWeightPair_brauerWeightConj]

/-- Intrinsic $G$-conjugacy on `MulAction.BrauerWeightPair` coincides with Broué $G$-conjugacy of
lifted pairs. -/
theorem isBrauerWeightConjugate_iff_isBroueConjugate (w₁ w₂ : BrauerWeightPair R G M) :
    IsBrauerWeightConjugate w₁ w₂ ↔
      IsBroueConjugate (ofBrauerWeightPair w₁) (ofBrauerWeightPair w₂) := by
  simp_rw [isBrauerWeightConjugate_iff, ← isBrauerWeightConjugateAt_iff,
    isBrauerWeightConjugateAt_iff_ofBrauerWeightPair, isBroueConjugate_iff]

/-- Reflexivity of `MulAction.IsBrauerWeightConjugate`. -/
theorem IsBrauerWeightConjugate.refl (w : BrauerWeightPair R G M) : IsBrauerWeightConjugate w w :=
  (isBrauerWeightConjugate_iff_isBroueConjugate w w).mpr (IsBroueConjugate.refl _)

/-- Symmetry of `MulAction.IsBrauerWeightConjugate`. -/
theorem IsBrauerWeightConjugate.symm {w₁ w₂ : BrauerWeightPair R G M}
    (h : IsBrauerWeightConjugate w₁ w₂) : IsBrauerWeightConjugate w₂ w₁ :=
  (isBrauerWeightConjugate_iff_isBroueConjugate w₂ w₁).mpr
    ((isBrauerWeightConjugate_iff_isBroueConjugate w₁ w₂).mp h).symm

/-- Transitivity of `MulAction.IsBrauerWeightConjugate`. -/
theorem IsBrauerWeightConjugate.trans {w₁ w₂ w₃ : BrauerWeightPair R G M}
    (h₁₂ : IsBrauerWeightConjugate w₁ w₂) (h₂₃ : IsBrauerWeightConjugate w₂ w₃) :
    IsBrauerWeightConjugate w₁ w₃ :=
  (isBrauerWeightConjugate_iff_isBroueConjugate w₁ w₃).mpr
    (((isBrauerWeightConjugate_iff_isBroueConjugate w₁ w₂).mp h₁₂).trans
      ((isBrauerWeightConjugate_iff_isBroueConjugate w₂ w₃).mp h₂₃))

/-- Broué $G$-conjugacy setoid on trace-saturated normalizer Brauer weights at $p$. -/
def traceSaturatedBrauerWeightSetoid (p : ℕ) :
    Setoid {w : BrouePair G (Submodule R M) // IsTraceSaturatedBrauerWeight p w} :=
  (brouePairSetoid G (Submodule R M)).comap Subtype.val

@[simp, grind =] lemma traceSaturatedBrauerWeightSetoid_r (p : ℕ)
    (w₁ w₂ : {w : BrouePair G (Submodule R M) // IsTraceSaturatedBrauerWeight p w}) :
    (traceSaturatedBrauerWeightSetoid p).r w₁ w₂ ↔ IsBroueConjugate w₁.1 w₂.1 := Iff.rfl

/-- Intrinsic $G$-conjugacy setoid on Weyl-invariant Brauer-quotient weights at $p$. -/
def weylBrauerWeightSetoid (p : ℕ) :
    Setoid {w : BrauerWeightPair R G M // IsWeylBrauerWeight p w} where
  r w₁ w₂ := IsBrauerWeightConjugate w₁.1 w₂.1
  iseqv := ⟨fun w ↦ IsBrauerWeightConjugate.refl w.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =] lemma weylBrauerWeightSetoid_r (p : ℕ)
    (w₁ w₂ : {w : BrauerWeightPair R G M // IsWeylBrauerWeight p w}) :
    (weylBrauerWeightSetoid p).r w₁ w₂ ↔ IsBrauerWeightConjugate w₁.1 w₂.1 := Iff.rfl

/-- Canonical bijection between $G$-conjugacy quotient sets of trace-saturated normalizer Brauer
weights and Weyl-invariant Brauer-quotient weights at $p$. -/
noncomputable def traceSaturatedClassEquivWeylBrauerClass (p : ℕ) :
    Quotient (traceSaturatedBrauerWeightSetoid (R := R) (G := G) (M := M) p) ≃
      Quotient (weylBrauerWeightSetoid (R := R) (G := G) (M := M) p) where
  toFun := Quotient.map' (traceSaturatedEquivWeylBrauerWeight p) fun w₁ w₂ h ↦
    (isBrauerWeightConjugate_iff_isBroueConjugate _ _).mpr
      ((ofBrauerWeightPair_toBrauerWeightPair w₁.2).symm ▸
        (ofBrauerWeightPair_toBrauerWeightPair w₂.2).symm ▸ h)
  invFun := Quotient.map' (traceSaturatedEquivWeylBrauerWeight p).symm fun w₁ w₂ h ↦
    (isBrauerWeightConjugate_iff_isBroueConjugate w₁.1 w₂.1).mp h
  left_inv := Quotient.ind' fun w ↦
    congrArg (Quotient.mk' (s := traceSaturatedBrauerWeightSetoid p))
    ((traceSaturatedEquivWeylBrauerWeight p).left_inv w)
  right_inv := Quotient.ind' fun w ↦ congrArg (Quotient.mk' (s := weylBrauerWeightSetoid p))
    ((traceSaturatedEquivWeylBrauerWeight p).right_inv w)

@[simp, grind =] lemma traceSaturatedClassEquivWeylBrauerClass_mk (p : ℕ)
    (w : {w : BrouePair G (Submodule R M) // IsTraceSaturatedBrauerWeight p w}) :
    traceSaturatedClassEquivWeylBrauerClass p
      (Quotient.mk (traceSaturatedBrauerWeightSetoid p) w) =
      Quotient.mk (weylBrauerWeightSetoid p) (traceSaturatedEquivWeylBrauerWeight p w) := rfl

variable (R M) in
/-- A submodule $V \le M(P)$ is a $W_G(P)$-equivariant direct summand if $V = \mathrm{im}(e_P)$ for
some $W_G(P)$-equivariant $R$-linear idempotent $e_P : M(P) \to_R M(P)$. -/
def IsWeylDirectSummand (P : Subgroup G) (V : Submodule R (IntrinsicBrauerQuotient R M P)) : Prop :=
  ∃ eP : IntrinsicBrauerQuotient R M P →ₗ[R] IntrinsicBrauerQuotient R M P,
    IsEquivariantLinearMap P.WeylGroup eP ∧ IsIdempotentElem eP ∧ LinearMap.range eP = V

@[simp, grind =] lemma isWeylDirectSummand_iff (P : Subgroup G)
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    IsWeylDirectSummand R M P V ↔
      ∃ eP : IntrinsicBrauerQuotient R M P →ₗ[R] IntrinsicBrauerQuotient R M P,
        IsEquivariantLinearMap P.WeylGroup eP ∧ IsIdempotentElem eP ∧ LinearMap.range eP = V :=
  Iff.rfl

/-- Every Weyl direct-summand submodule of $M(P)$ is $W_G(P)$-invariant. -/
theorem IsWeylDirectSummand.weyl_smul_le {P : Subgroup G}
    {V : Submodule R (IntrinsicBrauerQuotient R M P)} (hV : IsWeylDirectSummand R M P V)
    (q : P.WeylGroup) : q • V ≤ V := by
  rcases hV with ⟨eP, heq, _, rfl⟩; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨q • x, isEquivariantLinearMap_iff.mp heq q x⟩

/-- Every Weyl direct-summand submodule of $M(P)$ satisfies `IsGInvariantSubmodule P.WeylGroup`. -/
theorem IsWeylDirectSummand.isGInvariantSubmodule {P : Subgroup G}
    {V : Submodule R (IntrinsicBrauerQuotient R M P)} (hV : IsWeylDirectSummand R M P V) :
    IsGInvariantSubmodule P.WeylGroup V :=
  isGInvariantSubmodule_iff.mpr fun q x hx ↦
    hV.weyl_smul_le q (Submodule.smul_mem_pointwise_smul x q V hx)

/-- The full Brauer quotient $\top \le M(P)$ is a Weyl direct summand. -/
theorem IsWeylDirectSummand.top (P : Subgroup G) : IsWeylDirectSummand R M P ⊤ :=
  ⟨LinearMap.id, isEquivariantLinearMap_id, rfl, LinearMap.range_id⟩

/-- Weyl direct-summand Brauer weight $(P, V)$ at $p$: $p$ is prime, $P$ is a $p$-subgroup,
$V \neq \bot$, and $V$ is a $W_G(P)$-equivariant direct summand of $M(P)$. -/
def IsWeylSummandBrauerWeight (p : ℕ) (w : BrauerWeightPair R G M) : Prop :=
  p.Prime ∧ IsPGroup p w.subgroup ∧ w.summand ≠ ⊥ ∧ IsWeylDirectSummand R M w.subgroup w.summand

@[simp, grind =] lemma isWeylSummandBrauerWeight_iff (p : ℕ) (w : BrauerWeightPair R G M) :
    IsWeylSummandBrauerWeight p w ↔ p.Prime ∧ IsPGroup p w.subgroup ∧ w.summand ≠ ⊥ ∧
      IsWeylDirectSummand R M w.subgroup w.summand := Iff.rfl

/-- Every Weyl direct-summand Brauer weight is a Weyl-invariant Brauer-quotient weight. -/
theorem IsWeylSummandBrauerWeight.isWeylBrauerWeight {p : ℕ} {w : BrauerWeightPair R G M}
    (hw : IsWeylSummandBrauerWeight p w) : IsWeylBrauerWeight p w :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.weyl_smul_le⟩

/-- Intrinsic $G$-conjugation preserves `MulAction.IsWeylSummandBrauerWeight`. -/
theorem IsWeylSummandBrauerWeight.brauerWeightConj {p : ℕ} {w : BrauerWeightPair R G M}
    (hw : IsWeylSummandBrauerWeight p w) (g : G) :
    IsWeylSummandBrauerWeight p (MulAction.brauerWeightConj g w) := by
  rcases w with ⟨P, V⟩
  dsimp only [MulAction.brauerWeightConj, isWeylSummandBrauerWeight_iff,
    isWeylDirectSummand_iff] at hw ⊢
  rcases hw with ⟨hp, hP, hne, eP, heq, hidem, hrange⟩
  let φ := brauerQuotientConjLinearEquiv R M P g
  let ψ : P.WeylGroup ≃* (MulAut.conj g • P).WeylGroup :=
    (P.normalizerQuotientEquivMap (MulAut.conj g)).trans
      (Subgroup.normalizerQuotientCongr (by rw [Subgroup.pointwise_smul_def]; rfl))
  have hφ_smul (q : P.WeylGroup) (x : IntrinsicBrauerQuotient R M P) :
      φ (q • x) = ψ q • φ x := brauerQuotientConjLinearEquiv_weylGroup_smul P g q x
  refine ⟨hp, by
    change IsPGroup p ↥(MulAut.conj g • P); rw [Subgroup.pointwise_smul_def]; exact hP.map _,
    fun hbot ↦ hne (eq_bot_iff.mpr fun q hq ↦ ?_),
    φ.toLinearMap.comp (eP.comp φ.symm.toLinearMap),
    (isEquivariantLinearMap_iff (G := (MulAut.conj g • P).WeylGroup)).mpr fun q' x' ↦ ?_,
    LinearMap.ext fun x' ↦ ?_, ?_⟩
  · have hbot' : V.map φ.toLinearMap = ⊥ := hbot
    have hmem : φ q ∈ V.map φ.toLinearMap := ⟨q, hq, rfl⟩
    rw [hbot', Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot R).mpr (φ.injective (hmem.trans (map_zero φ).symm))
  · have hsymm : φ.symm (q' • x') = ψ.symm q' • φ.symm x' :=
      φ.injective (by rw [φ.apply_symm_apply, hφ_smul, ψ.apply_symm_apply, φ.apply_symm_apply])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
      isEquivariantLinearMap_iff.mp heq (ψ.symm q') (φ.symm x')]
    simpa [ψ.apply_symm_apply] using hφ_smul (ψ.symm q') (eP (φ.symm x'))
  · have h := LinearMap.congr_fun hidem (φ.symm x'); rw [mul_apply_eq_comp] at h ⊢
    simp [h]
  · have hrange' : LinearMap.range eP = V := hrange
    change LinearMap.range (φ.toLinearMap.comp (eP.comp φ.symm.toLinearMap)) =
      V.map φ.toLinearMap
    rw [← hrange']; ext x'; simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨y', hy'⟩ ↦ hy' ▸ ⟨eP (φ.symm y'), ⟨φ.symm y', rfl⟩, rfl⟩,
      fun ⟨_, ⟨y, hy⟩, hx'⟩ ↦ ⟨φ y, by simp [φ, ← hx', ← hy]⟩⟩

section PPermutationDescent
open scoped MulAction.PermFun PaperLib.MulAction
/-- In characteristic $p$, if $M$ is a $p$-permutation $R[G]$-module and $P \le G$ is a
$p$-subgroup, then $M(P)$ is a $p$-permutation $R[W_G(P)]$-module. -/
theorem IsPPermutationModule.intrinsicBrauerQuotient_weylGroup {p : ℕ} (hp : p.Prime)
    (P : Subgroup G) (hP : IsPGroup p P) (hpR : (p : R) = 0) (hM : IsPPermutationModule R G M) :
    IsPPermutationModule R P.WeylGroup (IntrinsicBrauerQuotient R M P) := by
  rcases isPPermutationModule_iff.mp hM with ⟨n, act, i, r, hi, hr, hcomp⟩
  let _ : MulAction G (Fin n) := act
  let f := Finsupp.linearEquivFunOnFinite R R (Fin n)
  have hret : IsEquivariantRetract R G M (Fin n → R) :=
    isEquivariantRetract_iff.mpr ⟨f.toLinearMap.comp i, r.comp f.symm.toLinearMap,
      (isEquivariantLinearMap_iff (G := G)).mpr fun g m ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hi g m]
        exact linearEquivFunOnFinite_permutationAction_apply n g (i m),
      (isEquivariantLinearMap_iff (G := G)).mpr fun g u ↦ by
        have hsymm : permutationAction R G (Fin n) g (f.symm u) = f.symm (g • u) :=
          f.injective (by rw [linearEquivFunOnFinite_permutationAction_apply n g (f.symm u),
            f.apply_symm_apply, f.apply_symm_apply])
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hsymm,
          hr g (f.symm u)],
      LinearMap.ext fun m ↦ by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomp m⟩
  let e := brauerPermutationEquiv (R := R) (Fin n) hp hP hpR
  exact ((isPPermutationModule_pi_of_finite (fixedPoints P (Fin n))).of_retract
    (isEquivariantRetract_iff.mpr ⟨e.symm.toLinearMap, e.toLinearMap,
      (isEquivariantLinearMap_iff (G := P.WeylGroup)).mpr
        (brauerPermutationEquiv_symm_weylGroup_smul hp hP hpR),
      (isEquivariantLinearMap_iff (G := P.WeylGroup)).mpr
        (brauerPermutationEquiv_weylGroup_smul hp hP hpR),
      LinearMap.ext e.apply_symm_apply⟩)).of_retract (hret.brauerQuotient_weylGroup P)

/-- Distributive $W_G(P)$-action on the summand of a `MulAction.IsWeylSummandBrauerWeight`. -/
@[instance_reducible]
noncomputable def weylSummandDistribMulAction {p : ℕ}
    (w : {w : BrauerWeightPair R G M // IsWeylSummandBrauerWeight p w}) :
    DistribMulAction w.1.subgroup.WeylGroup w.1.summand :=
  w.2.2.2.2.isGInvariantSubmodule.submoduleDistribMulAction
attribute [local instance] weylSummandDistribMulAction
/-- In characteristic $p$, for every Weyl direct-summand Brauer weight $(P, V)$ at $p$ on a
$p$-permutation $R[G]$-module $M$, $V$ is a $p$-permutation $R[W_G(P)]$-module. -/
theorem IsWeylSummandBrauerWeight.isPPermutationModule_summand {p : ℕ} (hpR : (p : R) = 0)
    (hM : IsPPermutationModule R G M)
    (w : {w : BrauerWeightPair R G M // IsWeylSummandBrauerWeight p w}) :
    IsPPermutationModule R w.1.subgroup.WeylGroup w.1.summand := by
  have hMP := hM.intrinsicBrauerQuotient_weylGroup w.2.1 w.1.subgroup w.2.2.1 hpR
  rcases w.2.2.2.2 with ⟨eP, heq, hidem, hrange⟩
  let rV : IntrinsicBrauerQuotient R M w.1.subgroup →ₗ[R] w.1.summand :=
    eP.codRestrict w.1.summand fun x ↦ hrange ▸ LinearMap.mem_range_self eP x
  refine hMP.of_retract (isEquivariantRetract_iff.mpr ⟨w.1.summand.subtype, rV,
    (isEquivariantLinearMap_iff (G := w.1.subgroup.WeylGroup)).mpr fun _ _ ↦ rfl,
    (isEquivariantLinearMap_iff (G := w.1.subgroup.WeylGroup)).mpr fun q x ↦
      Subtype.ext (isEquivariantLinearMap_iff.mp heq q x), ?_⟩)
  ext ⟨x, hx⟩; rw [← hrange] at hx; rcases hx with ⟨y, rfl⟩; exact LinearMap.congr_fun hidem y
end PPermutationDescent
/-- $P \le G$ is a Broué–Brauer vertex at $p$ of a $G$-equivariant endomorphism $e : M \to_R M$
if $p$ is prime, $P$ is a $p$-subgroup with $e(P) \neq 0$, and $P$ is maximal among such
$p$-subgroups. -/
def IsBroueBrauerVertex (p : ℕ) (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e)
    (P : Subgroup G) : Prop :=
  p.Prime ∧ IsPGroup p P ∧ brauerQuotientLinearMap P e he ≠ 0 ∧
    ∀ Q : Subgroup G, P ≤ Q → IsPGroup p Q → brauerQuotientLinearMap Q e he ≠ 0 → Q = P

@[simp, grind =] lemma isBroueBrauerVertex_iff (p : ℕ) (e : M →ₗ[R] M)
    (he : IsEquivariantLinearMap G e) (P : Subgroup G) :
    IsBroueBrauerVertex p e he P ↔ p.Prime ∧ IsPGroup p P ∧ brauerQuotientLinearMap P e he ≠ 0 ∧
      ∀ Q : Subgroup G, P ≤ Q → IsPGroup p Q → brauerQuotientLinearMap Q e he ≠ 0 → Q = P :=
  Iff.rfl

/-- Broué–Brauer vertices of a $G$-equivariant endomorphism $e$ are preserved under
$G$-conjugation. -/
theorem IsBroueBrauerVertex.conj_smul {p : ℕ} {e : M →ₗ[R] M} {he : IsEquivariantLinearMap G e}
    {P : Subgroup G} (hP : IsBroueBrauerVertex p e he P) (g : G) :
    IsBroueBrauerVertex p e he (MulAut.conj g • P) := by
  rcases hP with ⟨hp, hPp, hPne, hmax⟩
  refine ⟨hp, by rw [Subgroup.pointwise_smul_def]; exact hPp.map _,
    (brauerQuotientLinearMap_conj_smul_ne_zero_iff P g e he).mpr hPne, fun Q hle hQp hQne ↦ ?_⟩
  have hle' : P ≤ MulAut.conj g⁻¹ • Q := by
    have hsmul := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g⁻¹).mpr hle
    rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hsmul
  have hQne' : brauerQuotientLinearMap (MulAut.conj g⁻¹ • Q) e he ≠ 0 :=
    (brauerQuotientLinearMap_conj_smul_ne_zero_iff Q g⁻¹ e he).mpr hQne
  have hQp' : IsPGroup p ↥(MulAut.conj g⁻¹ • Q) := by
    rw [Subgroup.pointwise_smul_def]; exact hQp.map _
  have heq := congrArg (fun H : Subgroup G ↦ MulAut.conj g • H) (hmax _ hle' hQp' hQne')
  rwa [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at heq

/-- Every nonzero $G$-equivariant $R$-linear endomorphism $e \neq 0$ admits at least one
Broué–Brauer vertex $P \le G$ at any prime $p$. -/
theorem exists_isBroueBrauerVertex_of_ne_zero {p : ℕ} (hp : p.Prime) {e : M →ₗ[R] M}
    (he : IsEquivariantLinearMap G e) (he0 : e ≠ 0) :
    ∃ P : Subgroup G, IsBroueBrauerVertex p e he P := by
  let S : Set (Subgroup G) := {Q | IsPGroup p Q ∧ brauerQuotientLinearMap Q e he ≠ 0}
  have hne : S.Nonempty := ⟨⊥, IsPGroup.of_bot, fun hbr ↦ he0 <| LinearMap.ext fun m ↦ by
    have hq := LinearMap.congr_fun hbr (Submodule.Quotient.mk ⟨m, by simp⟩)
    rw [brauerQuotientLinearMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
      properSubgroupTraceSubmodule_bot, Submodule.mem_bot] at hq
    exact congrArg Subtype.val hq⟩
  obtain ⟨P, ⟨hPp, hPne⟩, hmax⟩ := S.toFinite.exists_maximal hne
  exact ⟨P, hp, hPp, hPne, fun Q hle hQp hQne ↦ le_antisymm (hmax ⟨hQp, hQne⟩ hle) hle⟩

/-- The zero endomorphism $0 : M \to_R M$ admits no Broué–Brauer vertex. -/
theorem not_isBroueBrauerVertex_zero (p : ℕ) (P : Subgroup G) :
    ¬ IsBroueBrauerVertex p (0 : M →ₗ[R] M) IsEquivariantLinearMap.zero P := fun h ↦
  h.2.2.1 <| LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun m ↦ by
    rw [brauerQuotientLinearMap_mk P (0 : M →ₗ[R] M) IsEquivariantLinearMap.zero m,
      LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact (show fixedPointsSubmoduleMap P (0 : M →ₗ[R] M) IsEquivariantLinearMap.zero m = 0 from
      Subtype.ext rfl) ▸ Submodule.zero_mem _
end CorrespondenceAndSummands

section WeightAndVertexWitnesses
open scoped MulAction.PermFun
/-- Proper equivariant idempotent on $(\mathrm{Fin}\,3 \to \mathbb{Z}/2\mathbb{Z})^2$ under
$\mathfrak{S}_3$ admitting a nontrivial proper Broué–Brauer vertex at $p = 2$. -/
theorem exists_proper_idempotent_isBroueBrauerVertex_perm_fin_three :
    ∃ (P : Subgroup (Equiv.Perm (Fin 3)))
      (e : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)))
      (he : IsEquivariantLinearMap (Equiv.Perm (Fin 3)) e),
      P ≠ ⊥ ∧ P ≠ ⊤ ∧ IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ LinearMap.id ∧
        IsBroueBrauerVertex 2 e he P := by
  obtain ⟨P, e, he, hne_bot, hP2, hidem, he0, he1, hbr⟩ :=
    exists_proper_idempotent_brauerQuotientLinearMap_ne_zero_perm_fin_three
  have hcard_S3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hcard_le (Q : Subgroup (Equiv.Perm (Fin 3))) (hQp : IsPGroup 2 Q) : Nat.card Q ≤ 2 := by
    rcases IsPGroup.iff_card.mp hQp with ⟨k, hk⟩
    have hdvd : 2 ^ k ∣ 6 := hk ▸ hcard_S3 ▸ Subgroup.card_subgroup_dvd_card Q
    have hk_le : k ≤ 1 := by
      by_contra hk2; obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      exact absurd (dvd_trans (⟨2 ^ m, by ring⟩ : 4 ∣ 2 ^ (m + 2)) hdvd) (by decide)
    rw [hk]; interval_cases k <;> decide
  have : Nontrivial P := P.bot_or_nontrivial.resolve_left hne_bot
  have hP_ge : 2 ≤ Nat.card P := Nat.succ_le_of_lt Finite.one_lt_card
  have hne_top : P ≠ ⊤ := fun htop ↦ by
    have hP6 : Nat.card P = 6 := by rw [htop, Subgroup.card_top, hcard_S3]
    have := hcard_le P hP2; omega
  exact ⟨P, e, he, hne_bot, hne_top, hidem, he0, he1, Nat.prime_two, hP2, hbr,
    fun Q hle hQp _ ↦ (Subgroup.eq_of_le_of_card_ge hle ((hcard_le Q hQp).trans hP_ge)).symm⟩

/-- Brauer class $\overline{(1, 1)} \in (\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z})(\bot)$ of the
diagonal vector $(1, 1)$ under $\mathfrak{S}_2$. -/
noncomputable def permFinTwoDiagBrauerClass :
    IntrinsicBrauerQuotient (ZMod 2) (Fin 2 → ZMod 2) (⊥ : Subgroup (Equiv.Perm (Fin 2))) :=
  Submodule.Quotient.mk ⟨fun _ ↦ 1, by simp⟩

private lemma permFinTwoDiagBrauerClass_ne_zero : permFinTwoDiagBrauerClass ≠ 0 := fun h0 ↦ by
  have hm := (Submodule.Quotient.mk_eq_zero _).mp h0
  rw [properSubgroupTraceSubmodule_bot, Submodule.mem_bot] at hm
  exact one_ne_zero (congrFun (congrArg Subtype.val hm) 0)

private lemma weyl_smul_permFinTwoDiagBrauerClass
    (q : (⊥ : Subgroup (Equiv.Perm (Fin 2))).WeylGroup) :
    q • permFinTwoDiagBrauerClass = permFinTwoDiagBrauerClass :=
  Quotient.inductionOn' q fun n ↦ by
    rw [permFinTwoDiagBrauerClass, quotientGroup_mk_smul_brauerQuotient,
      normalizer_smul_brauerQuotient_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ ↦ rfl))

/-- On $\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z}$ under $\mathfrak{S}_2$ at $p = 2$,
$(\bot, \mathbb{F}_2 \cdot \overline{(1, 1)})$ is a Weyl-invariant Brauer-quotient weight. -/
theorem isWeylBrauerWeight_span_permFinTwoDiagBrauerClass :
    IsWeylBrauerWeight 2 (⟨⊥, Submodule.span (ZMod 2) {permFinTwoDiagBrauerClass}⟩ :
      BrauerWeightPair (ZMod 2) (Equiv.Perm (Fin 2)) (Fin 2 → ZMod 2)) := by
  refine ⟨Nat.prime_two, IsPGroup.of_bot, fun hbot ↦ permFinTwoDiagBrauerClass_ne_zero ?_,
    fun q ↦ ?_⟩
  · have hmem : permFinTwoDiagBrauerClass ∈ Submodule.span (ZMod 2) {permFinTwoDiagBrauerClass} :=
      Submodule.subset_span (Set.mem_singleton _)
    rwa [show Submodule.span (ZMod 2) {permFinTwoDiagBrauerClass} = ⊥ from hbot, Submodule.mem_bot]
      at hmem
  · rintro _ ⟨_, hx, rfl⟩; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [DistribSMul.toLinearMap_apply, smul_comm, weyl_smul_permFinTwoDiagBrauerClass]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))

/-- On $\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z}$ under $\mathfrak{S}_2$ at $p = 2$,
$(\bot, \mathbb{F}_2 \cdot \overline{(1, 1)})$ is not a Weyl direct-summand Brauer weight. -/
theorem not_isWeylSummandBrauerWeight_span_permFinTwoDiagBrauerClass :
    ¬ IsWeylSummandBrauerWeight 2 (⟨⊥, Submodule.span (ZMod 2) {permFinTwoDiagBrauerClass}⟩ :
      BrauerWeightPair (ZMod 2) (Equiv.Perm (Fin 2)) (Fin 2 → ZMod 2)) := by
  let P : Subgroup (Equiv.Perm (Fin 2)) := ⊥
  rintro ⟨_, _, _, eP, heq, hidem, hrange⟩
  let b₀ : fixedPointsSubmodule (ZMod 2) (Fin 2 → ZMod 2) P :=
    ⟨fun i ↦ if i = 0 then 1 else 0, by simp [P]⟩
  let b₁ : fixedPointsSubmodule (ZMod 2) (Fin 2 → ZMod 2) P :=
    ⟨fun i ↦ if i = 1 then 1 else 0, by simp [P]⟩
  have hadd : Submodule.Quotient.mk b₀ + Submodule.Quotient.mk b₁ = permFinTwoDiagBrauerClass := by
    rw [← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ ?_))
    change (if i = 0 then (1 : ZMod 2) else 0) + (if i = 1 then 1 else 0) = 1
    revert i; decide
  let nswap : Subgroup.normalizer (P : Set (Equiv.Perm (Fin 2))) :=
    ⟨Equiv.swap 0 1, Subgroup.mem_normalizer_iff.mpr fun x ↦ by
      simp only [P, Subgroup.mem_bot]; revert x; decide⟩
  let qswap : P.WeylGroup := QuotientGroup.mk nswap
  have hswap_b₀ : qswap • (Submodule.Quotient.mk b₀ :
      IntrinsicBrauerQuotient (ZMod 2) (Fin 2 → ZMod 2) P) = Submodule.Quotient.mk b₁ := by
    rw [quotientGroup_mk_smul_brauerQuotient, normalizer_smul_brauerQuotient_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ ?_))
    change (if (Equiv.swap (0 : Fin 2) 1)⁻¹ • i = 0 then (1 : ZMod 2) else 0) =
      if i = 1 then 1 else 0
    revert i; decide
  rcases Submodule.mem_span_singleton.mp
      (hrange ▸ LinearMap.mem_range_self eP (Submodule.Quotient.mk b₀)) with ⟨r, hr⟩
  have he_b₁ : eP (Submodule.Quotient.mk b₁) = eP (Submodule.Quotient.mk b₀) := by
    rw [← hswap_b₀, isEquivariantLinearMap_iff.mp heq qswap, ← hr, smul_comm,
      weyl_smul_permFinTwoDiagBrauerClass]
  rcases (hrange.symm ▸ Submodule.subset_span (Set.mem_singleton permFinTwoDiagBrauerClass) :
      permFinTwoDiagBrauerClass ∈ LinearMap.range eP) with ⟨u, hu⟩
  have he_v₀ : eP permFinTwoDiagBrauerClass = permFinTwoDiagBrauerClass := by
    have h := LinearMap.congr_fun hidem u; rwa [mul_apply_eq_comp, hu] at h
  apply permFinTwoDiagBrauerClass_ne_zero
  rw [← he_v₀, ← hadd, map_add, he_b₁, ← hr, ← add_smul, CharTwo.add_self_eq_zero r, zero_smul]

/-- Counterexample witness separating `MulAction.IsWeylBrauerWeight` from
`MulAction.IsWeylSummandBrauerWeight` on $\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z}$ under
$\mathfrak{S}_2$ at $p = 2$. -/
theorem exists_isWeylBrauerWeight_not_isWeylSummandBrauerWeight_perm_fin_two :
    ∃ w : BrauerWeightPair (ZMod 2) (Equiv.Perm (Fin 2)) (Fin 2 → ZMod 2),
      IsWeylBrauerWeight 2 w ∧ ¬ IsWeylSummandBrauerWeight 2 w :=
  ⟨⟨⊥, Submodule.span (ZMod 2) {permFinTwoDiagBrauerClass}⟩,
    isWeylBrauerWeight_span_permFinTwoDiagBrauerClass,
    not_isWeylSummandBrauerWeight_span_permFinTwoDiagBrauerClass⟩
end WeightAndVertexWitnesses
end BroueWeightCorrespondence
end MulAction
