module

public import PaperLib.GroupTheory.Profinite.SubgroupTopology
public import Mathlib.GroupTheory.PGroup

/-!
# Formations of Finite Abelian Groups and Full Pro-$\mathcal{C}$ Topologies

This module develops formations $\mathcal{C}$ of finite abelian groups, standard positive and
negative formation benchmarks, and full pro-$\mathcal{C}$ subgroup families and group topologies
(following Ribes–Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, §§2.1 and 3.1, and
Bourbaki, *General Topology*, Chapter III, §1):

1. **Formations of finite abelian groups (`AddCommGroup.IsFiniteFormation`)**:
   `AddCommGroup.GroupClass` and `AddCommGroup.IsFiniteFormation` (finiteness, trivial groups, and
   closure under additive isomorphisms, quotients, and finite subdirect products), together with
   derived closure under surjective homomorphisms (`of_surjective`), finite direct products
   (`finPi_mem`, `pi_mem`, `prod_mem`), and binary kernel intersections
   (`inter_mem_of_quotient_mem`).
2. **Standard formations and separation witnesses**:
   `allFiniteClass`, `finitePGroupClass`, `subsingletonClass`, and `finiteCyclicClass`, including
   the failure of subdirect closure for finite cyclic abelian groups
   (`not_isFiniteFormation_finiteCyclicClass` via `ULift (ZMod 2 × ZMod 2)`) and pairwise
   separation witnesses across arbitrary universes.
3. **Full pro-$\mathcal{C}$ subgroup families and topologies (`proCSubgroups`,
   `fullProCTopology`)**:
   Upward saturation (`mem_proCSubgroups_of_le`), filtered finite-index structure
   (`isFilteredFiniteIndex_proCSubgroups`), identification of open subgroups of `fullProCTopology`
   with `proCSubgroups` (`isOpen_addSubgroup_fullProCTopology_iff`), and cofinality equality
   (`profiniteTopology_eq_fullProCTopology`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `AddCommGroup.GroupClass`, `AddCommGroup.IsFiniteFormation`,
  `AddCommGroup.IsFiniteFormation.of_surjective`, `AddCommGroup.IsFiniteFormation.finPi_mem`,
  `AddCommGroup.IsFiniteFormation.pi_mem`, `AddCommGroup.IsFiniteFormation.prod_mem`,
  `AddCommGroup.IsFiniteFormation.inter_mem_of_quotient_mem`
* `AddCommGroup.allFiniteClass`, `AddCommGroup.finitePGroupClass`,
  `AddCommGroup.subsingletonClass`, `AddCommGroup.finiteCyclicClass`,
  `AddCommGroup.not_isFiniteFormation_finiteCyclicClass`
* `AddCommGroup.proCSubgroups`, `AddCommGroup.isFilteredFiniteIndex_proCSubgroups`,
  `AddCommGroup.mem_proCSubgroups_of_le`, `AddCommGroup.fullProCTopology`,
  `AddCommGroup.isOpen_addSubgroup_fullProCTopology_iff`,
  `AddCommGroup.profiniteTopology_eq_fullProCTopology`
-/

public section

universe u

namespace AddCommGroup

/-- A class of additive commutative groups in universe `u`, represented as a predicate on types
equipped with an `AddCommGroup` structure. -/
abbrev GroupClass : Type (u + 1) :=
  ∀ (A : Type u) [AddCommGroup A], Prop

/-- A *formation of finite abelian groups* is a class `ℭ` of finite additive commutative groups
containing all trivial groups and closed under additive group isomorphisms, quotients, and finite
subdirect products (Ribes–Zalesskii, *Profinite Groups*). -/
class IsFiniteFormation (ℭ : GroupClass.{u}) : Prop where
  /-- Every group belonging to the formation is finite. -/
  finite_of_mem : ∀ {A : Type u} [AddCommGroup A], ℭ A → Finite A
  /-- Every subsingleton (trivial) abelian group belongs to the formation. -/
  of_subsingleton : ∀ (A : Type u) [AddCommGroup A] [Subsingleton A], ℭ A
  /-- Membership in the formation is preserved along additive group isomorphisms. -/
  of_addEquiv : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B], (A ≃+ B) → ℭ A → ℭ B
  /-- Membership in the formation passes to quotient abelian groups. -/
  quotient_mem : ∀ {K : Type u} [AddCommGroup K], ℭ K → ∀ (H : AddSubgroup K), ℭ (K ⧸ H)
  /-- The formation is closed under finite subdirect products: any subgroup `K ≤ ∀ j : Fin r, H j`
  whose coordinate projections `K → H j` are all surjective belongs to `ℭ` whenever all factors
  `H j` belong to `ℭ`. -/
  subdirect_mem : ∀ {r : ℕ} {H : Fin r → Type u} [∀ j, AddCommGroup (H j)],
    (∀ j, ℭ (H j)) → ∀ (K : AddSubgroup (∀ j, H j)),
      (∀ j, Function.Surjective (fun k : K ↦ k.1 j)) → ℭ K

section FormationClosure

private def piEquivOfEquiv {ι J : Type*} (H : ι → Type u) [∀ i, AddCommGroup (H i)]
    (e : J ≃ ι) : (∀ j : J, H (e j)) ≃+ (∀ i : ι, H i) :=
  AddEquiv.symm
    { toFun := fun g j ↦ g (e j)
      invFun := fun f i ↦ e.apply_symm_apply i ▸ f (e.symm i)
      left_inv := fun g ↦ funext fun i ↦
        eq_of_heq ((eqRec_heq _ _).trans (congr_arg_heq g (e.apply_symm_apply i)))
      right_inv := fun f ↦ funext fun j ↦
        eq_of_heq ((eqRec_heq _ _).trans (by rw [e.symm_apply_apply]))
      map_add' := fun _ _ ↦ rfl }

private def finTwoType (A B : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => A
  | ⟨_ + 1, _⟩ => B

@[instance_reducible]
private def finTwoInst (A B : Type u) [instA : AddCommGroup A] [instB : AddCommGroup B] :
    ∀ j : Fin 2, AddCommGroup (finTwoType A B j)
  | ⟨0, _⟩ => instA
  | ⟨_ + 1, _⟩ => instB

private theorem finTwoMem {ℭ : GroupClass.{u}} {A B : Type u} [instA : AddCommGroup A]
    [instB : AddCommGroup B] (hA : ℭ A) (hB : ℭ B) :
    ∀ j : Fin 2, @ℭ (finTwoType A B j) (finTwoInst A B j)
  | ⟨0, _⟩ => hA
  | ⟨_ + 1, _⟩ => hB

private def finTwoMk {A B : Type u} (a : A) (b : B) : ∀ j : Fin 2, finTwoType A B j
  | ⟨0, _⟩ => a
  | ⟨_ + 1, _⟩ => b

variable {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]

/-- Membership in a formation of finite abelian groups is invariant under additive group
isomorphisms. -/
theorem IsFiniteFormation.addEquiv_iff {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : ℭ A ↔ ℭ B :=
  ⟨IsFiniteFormation.of_addEquiv e, IsFiniteFormation.of_addEquiv e.symm⟩

/-- A formation of finite abelian groups is closed under surjective homomorphisms. -/
theorem IsFiniteFormation.of_surjective {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (hA : ℭ A) : ℭ B :=
  IsFiniteFormation.of_addEquiv (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
    (IsFiniteFormation.quotient_mem hA f.ker)

/-- A formation of finite abelian groups is closed under `Fin r`-indexed direct products. -/
theorem IsFiniteFormation.finPi_mem {r : ℕ} {H : Fin r → Type u} [∀ j, AddCommGroup (H j)]
    (hH : ∀ j, ℭ (H j)) : ℭ (∀ j, H j) := by
  classical
  have htop : ℭ (⊤ : AddSubgroup (∀ j, H j)) :=
    IsFiniteFormation.subdirect_mem hH ⊤ fun j y ↦
      ⟨⟨Function.update 0 j y, trivial⟩, Function.update_self j y 0⟩
  exact IsFiniteFormation.of_addEquiv AddSubgroup.topEquiv htop

/-- A formation of finite abelian groups is closed under finite dependent direct products. -/
theorem IsFiniteFormation.pi_mem {ι : Type u} [Finite ι] {H : ι → Type u}
    [∀ i, AddCommGroup (H i)] (hH : ∀ i, ℭ (H i)) : ℭ (∀ i, H i) := by
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact IsFiniteFormation.of_addEquiv (piEquivOfEquiv H e)
    (IsFiniteFormation.finPi_mem fun j ↦ hH (e j))

/-- A formation of finite abelian groups is closed under binary direct products. -/
theorem IsFiniteFormation.prod_mem {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (hA : ℭ A) (hB : ℭ B) : ℭ (A × B) := by
  let _ : ∀ j : Fin 2, AddCommGroup (finTwoType A B j) := finTwoInst A B
  let e : (∀ j : Fin 2, finTwoType A B j) ≃+ A × B :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ finTwoMk p.1 p.2
      left_inv := fun f ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact IsFiniteFormation.of_addEquiv e (IsFiniteFormation.finPi_mem (finTwoMem hA hB))

/-- Subdirect intersection closure: if `G ⧸ N₁` and `G ⧸ N₂` belong to a formation `ℭ` of finite
abelian groups, then `G ⧸ (N₁ ⊓ N₂)` also belongs to `ℭ`. -/
theorem IsFiniteFormation.inter_mem_of_quotient_mem {G : Type u} [AddCommGroup G]
    {N₁ N₂ : AddSubgroup G} (h₁ : ℭ (G ⧸ N₁)) (h₂ : ℭ (G ⧸ N₂)) :
    ℭ (G ⧸ (N₁ ⊓ N₂)) := by
  let _ : ∀ j : Fin 2, AddCommGroup (finTwoType (G ⧸ N₁) (G ⧸ N₂) j) :=
    finTwoInst (G ⧸ N₁) (G ⧸ N₂)
  let φ : G →+ ∀ j : Fin 2, finTwoType (G ⧸ N₁) (G ⧸ N₂) j :=
    { toFun := fun x ↦ finTwoMk (QuotientAddGroup.mk' N₁ x) (QuotientAddGroup.mk' N₂ x)
      map_zero' := by ext j; fin_cases j <;> rfl
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> rfl }
  have hsurj : ∀ j : Fin 2, Function.Surjective (fun k : φ.range ↦ k.1 j) := fun j ↦ by
    fin_cases j
    · intro y; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N₁ y; exact ⟨⟨φ x, x, rfl⟩, rfl⟩
    · intro y; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N₂ y; exact ⟨⟨φ x, x, rfl⟩, rfl⟩
  have hrange : ℭ φ.range := IsFiniteFormation.subdirect_mem (finTwoMem h₁ h₂) φ.range hsurj
  have hker : φ.ker = N₁ ⊓ N₂ := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_inf]
    refine ⟨fun hx ↦ ⟨(QuotientAddGroup.eq_zero_iff x).mp (congrFun hx 0),
      (QuotientAddGroup.eq_zero_iff x).mp (congrFun hx 1)⟩, ?_⟩
    rintro ⟨hx₁, hx₂⟩; ext j; fin_cases j
    · exact (QuotientAddGroup.eq_zero_iff x).mpr hx₁
    · exact (QuotientAddGroup.eq_zero_iff x).mpr hx₂
  let e : φ.range ≃+ (G ⧸ (N₁ ⊓ N₂)) :=
    (QuotientAddGroup.quotientKerEquivRange φ).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hker)
  exact IsFiniteFormation.of_addEquiv e hrange

end FormationClosure

section StandardFormations

/-- The class of all finite additive commutative groups in universe `u`. -/
def allFiniteClass : GroupClass.{u} :=
  fun A [AddCommGroup A] ↦ Finite A

/-- Definitional unfolding of `AddCommGroup.allFiniteClass`. -/
theorem allFiniteClass_def :
    allFiniteClass.{u} = fun A [AddCommGroup A] ↦ Finite A := by rfl

@[simp, grind =]
theorem allFiniteClass_apply (A : Type u) [AddCommGroup A] :
    allFiniteClass A ↔ Finite A := Iff.rfl

/-- The class of all finite abelian groups is a formation of finite abelian groups. -/
instance instIsFiniteFormationAllFiniteClass : IsFiniteFormation allFiniteClass.{u} where
  finite_of_mem h := h
  of_subsingleton _ _ _ := Finite.of_subsingleton
  of_addEquiv e h := @Finite.of_equiv _ _ h e.toEquiv
  quotient_mem {K} _ h H := @Finite.of_surjective K (K ⧸ H) h _ (QuotientAddGroup.mk'_surjective H)
  subdirect_mem {_ H} instH hH _ _ := by
    let _ := instH
    have : ∀ j, Finite (H j) := hH
    exact Subtype.finite

/-- The class of finite additive commutative `p`-groups (finite abelian groups `A` whose
multiplicative counterpart `Multiplicative A` is a `p`-group). -/
def finitePGroupClass (p : ℕ) : GroupClass.{u} :=
  fun A [AddCommGroup A] ↦ Finite A ∧ IsPGroup p (Multiplicative A)

/-- Definitional unfolding of `AddCommGroup.finitePGroupClass`. -/
theorem finitePGroupClass_def (p : ℕ) :
    finitePGroupClass.{u} p =
      fun A [AddCommGroup A] ↦ Finite A ∧ IsPGroup p (Multiplicative A) := by rfl

@[simp, grind =]
theorem finitePGroupClass_apply (p : ℕ) (A : Type u) [AddCommGroup A] :
    finitePGroupClass p A ↔ Finite A ∧ IsPGroup p (Multiplicative A) := Iff.rfl

private lemma isPGroup_multiplicative_of_surjective {p : ℕ} {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f)
    (hA : IsPGroup p (Multiplicative A)) : IsPGroup p (Multiplicative B) := by
  intro b
  obtain ⟨a, ha⟩ := hf (Multiplicative.toAdd b)
  obtain ⟨k, hk⟩ := hA (Multiplicative.ofAdd a)
  refine ⟨k, ?_⟩
  rw [← ofAdd_toAdd b, ← ha, ← ofAdd_nsmul, ← map_nsmul]
  have hka : (p ^ k) • a = 0 := by
    simpa [← ofAdd_nsmul] using hk
  simp [hka]

/-- For every `p : ℕ` (and in particular every prime `p`), the class of finite abelian `p`-groups
is a formation of finite abelian groups. -/
instance instIsFiniteFormationFinitePGroupClass (p : ℕ) :
    IsFiniteFormation (finitePGroupClass.{u} p) where
  finite_of_mem h := h.1
  of_subsingleton A instA instSub := by
    let _ := instA
    let _ := instSub
    exact ⟨Finite.of_subsingleton, IsPGroup.of_subsingleton p (Multiplicative A)⟩
  of_addEquiv {A B} instA instB e h := by
    let _ := instA
    let _ := instB
    exact ⟨@Finite.of_equiv _ _ h.1 e.toEquiv,
      isPGroup_multiplicative_of_surjective e.toAddMonoidHom e.surjective h.2⟩
  quotient_mem {K} instK h H := by
    let _ := instK
    exact ⟨@Finite.of_surjective K (K ⧸ H) h.1 _ (QuotientAddGroup.mk'_surjective H),
      isPGroup_multiplicative_of_surjective (QuotientAddGroup.mk' H)
        (QuotientAddGroup.mk'_surjective H) h.2⟩
  subdirect_mem {r H} instH hH K _ := by
    let _ := instH
    have : ∀ j, Finite (H j) := fun j ↦ (hH j).1
    refine ⟨Subtype.finite, fun k ↦ ?_⟩
    let x : K := Multiplicative.toAdd k
    choose n hn using fun j : Fin r ↦ (hH j).2 (Multiplicative.ofAdd (x.1 j))
    refine ⟨∑ j : Fin r, n j, ?_⟩
    have hx : (p ^ ∑ j : Fin r, n j) • x = 0 := by
      apply Subtype.ext
      ext j
      obtain ⟨m, hm⟩ := pow_dvd_pow p
        (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (n i)) (Finset.mem_univ j))
      have hnj : (p ^ n j) • x.1 j = 0 := by
        simpa [← ofAdd_nsmul] using hn j
      change (p ^ ∑ i : Fin r, n i) • x.1 j = 0
      rw [hm, mul_nsmul, hnj, smul_zero]
    rw [← ofAdd_toAdd k, ← ofAdd_nsmul]
    simpa [x] using congrArg Multiplicative.ofAdd hx

/-- The class of trivial (subsingleton) additive commutative groups in universe `u`. -/
def subsingletonClass : GroupClass.{u} :=
  fun A [AddCommGroup A] ↦ Subsingleton A

/-- Definitional unfolding of `AddCommGroup.subsingletonClass`. -/
theorem subsingletonClass_def :
    subsingletonClass.{u} = fun A [AddCommGroup A] ↦ Subsingleton A := by rfl

@[simp, grind =]
theorem subsingletonClass_apply (A : Type u) [AddCommGroup A] :
    subsingletonClass A ↔ Subsingleton A := Iff.rfl

/-- The class of trivial (subsingleton) abelian groups is a formation of finite abelian groups. -/
instance instIsFiniteFormationSubsingletonClass : IsFiniteFormation subsingletonClass.{u} where
  finite_of_mem h := @Finite.of_subsingleton _ h
  of_subsingleton _ _ h := h
  of_addEquiv {A B} instA instB e h := by
    let _ := instA
    let _ := instB
    have : Subsingleton A := h
    exact e.symm.injective.subsingleton
  quotient_mem {K} instK h H := by
    let _ := instK
    exact ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H b
      rw [@Subsingleton.elim K h x y]⟩
  subdirect_mem {_ H} instH hH K _ := by
    let _ := instH
    have : ∀ j, Subsingleton (H j) := hH
    exact inferInstanceAs (Subsingleton K)

/-- The class of finite cyclic additive commutative groups in universe `u`. -/
def finiteCyclicClass : GroupClass.{u} :=
  fun A [AddCommGroup A] ↦ Finite A ∧ IsAddCyclic A

/-- Definitional unfolding of `AddCommGroup.finiteCyclicClass`. -/
theorem finiteCyclicClass_def :
    finiteCyclicClass.{u} = fun A [AddCommGroup A] ↦ Finite A ∧ IsAddCyclic A := by rfl

@[simp, grind =]
theorem finiteCyclicClass_apply (A : Type u) [AddCommGroup A] :
    finiteCyclicClass A ↔ Finite A ∧ IsAddCyclic A := Iff.rfl

/-- Every trivial (subsingleton) abelian group belongs to `finiteCyclicClass`. -/
theorem finiteCyclicClass_of_subsingleton (A : Type u) [AddCommGroup A] [Subsingleton A] :
    finiteCyclicClass A :=
  ⟨Finite.of_subsingleton, ⟨0, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩⟩

/-- Membership in `finiteCyclicClass` is preserved along additive group isomorphisms. -/
theorem finiteCyclicClass_of_addEquiv {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (hA : finiteCyclicClass A) : finiteCyclicClass B := by
  obtain ⟨hfin, ⟨g, hg⟩⟩ := hA
  refine ⟨@Finite.of_equiv _ _ hfin e.toEquiv, ⟨e g, fun b ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := hg (e.symm b)
  dsimp only at hn
  exact ⟨n, by dsimp only; rw [← map_zsmul, hn, e.apply_symm_apply]⟩

/-- Membership in `finiteCyclicClass` passes to quotient abelian groups. -/
theorem finiteCyclicClass_quotient {K : Type u} [AddCommGroup K] (hK : finiteCyclicClass K)
    (H : AddSubgroup K) : finiteCyclicClass (K ⧸ H) := by
  obtain ⟨hfin, ⟨g, hg⟩⟩ := hK
  refine ⟨@Finite.of_surjective K (K ⧸ H) hfin _ (QuotientAddGroup.mk'_surjective H),
    ⟨QuotientAddGroup.mk' H g, fun q ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := QuotientAddGroup.mk'_surjective H q
  obtain ⟨n, hn⟩ := hg k
  dsimp only at hn
  exact ⟨n, by dsimp only; rw [← map_zsmul, hn]⟩

/-- The Klein four-group `ULift (ZMod 2 × ZMod 2)` is not cyclic and therefore does not belong to
`AddCommGroup.finiteCyclicClass`. -/
theorem not_finiteCyclicClass_ulift_zmod_two_prod :
    ¬ finiteCyclicClass.{u} (ULift.{u} (ZMod 2 × ZMod 2)) := by
  rintro ⟨_, ⟨⟨g⟩, hg⟩⟩
  have h2zmod : ∀ x : ZMod 2, (2 : ℤ) • x = 0 := fun x ↦ by fin_cases x <;> rfl
  have h2g : (2 : ℤ) • g = 0 := Prod.ext (h2zmod g.1) (h2zmod g.2)
  have hzsmul : ∀ n : ℤ, n • g = 0 ∨ n • g = g := fun n ↦ by
    have hdiv : (2 : ℤ) * (n / 2) + n % 2 = n := by omega
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · exact Or.inl <| (congrArg (· • g) hdiv.symm).trans
        (by rw [h0, add_zero, mul_comm, mul_smul, h2g, smul_zero])
    · exact Or.inr <| (congrArg (· • g) hdiv.symm).trans
        (by rw [h1, add_smul, mul_comm, mul_smul, h2g, smul_zero, zero_add, one_smul])
  obtain ⟨n₁, hn₁⟩ := hg ⟨(1, 0)⟩
  obtain ⟨n₂, hn₂⟩ := hg ⟨(0, 1)⟩
  have heq₁ : n₁ • g = (1, 0) := congrArg ULift.down hn₁
  have heq₂ : n₂ • g = (0, 1) := congrArg ULift.down hn₂
  have hg_eq : g = (1, 0) := (hzsmul n₁).elim
    (fun h0 ↦ absurd (congrArg Prod.fst (h0.symm.trans heq₁)) zero_ne_one)
    (fun hg1 ↦ hg1.symm.trans heq₁)
  exact (hzsmul n₂).elim
    (fun h0 ↦ zero_ne_one (congrArg Prod.snd (h0.symm.trans heq₂)))
    (fun hg2 ↦ one_ne_zero (congrArg Prod.fst (hg_eq.symm.trans (hg2.symm.trans heq₂))))

/-- Negative benchmark: the class of finite cyclic abelian groups is *not* a formation of finite
abelian groups, because `ULift (ZMod 2)` is cyclic while its direct square
`ULift (ZMod 2 × ZMod 2)` is not cyclic. -/
theorem not_isFiniteFormation_finiteCyclicClass :
    ¬ IsFiniteFormation finiteCyclicClass.{u} := by
  intro hform
  have hZ2 : finiteCyclicClass.{u} (ULift.{u} (ZMod 2)) := by
    refine ⟨Finite.of_equiv (ZMod 2) Equiv.ulift.symm, ⟨⟨1⟩, fun ⟨x⟩ ↦ ?_⟩⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hprod : finiteCyclicClass.{u} (ULift.{u} (ZMod 2) × ULift.{u} (ZMod 2)) :=
    @IsFiniteFormation.prod_mem finiteCyclicClass.{u} hform _ _ _ _ hZ2 hZ2
  let e : ULift.{u} (ZMod 2) × ULift.{u} (ZMod 2) ≃+ ULift.{u} (ZMod 2 × ZMod 2) :=
    { toFun := fun p ↦ ⟨(p.1.down, p.2.down)⟩
      invFun := fun q ↦ (⟨q.down.1⟩, ⟨q.down.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact not_finiteCyclicClass_ulift_zmod_two_prod (finiteCyclicClass_of_addEquiv e hprod)

/-- The Klein four-group `ULift (ZMod 2 × ZMod 2)` belongs to `finitePGroupClass 2`. -/
theorem finitePGroupClass_ulift_zmod_two_prod :
    finitePGroupClass.{u} 2 (ULift.{u} (ZMod 2 × ZMod 2)) := by
  refine ⟨Finite.of_equiv (ZMod 2 × ZMod 2) Equiv.ulift.symm, fun k ↦ ⟨1, ?_⟩⟩
  rw [← ofAdd_toAdd k, ← ofAdd_nsmul]
  rcases Multiplicative.toAdd k with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

/-- For every prime `p`, `ULift (ZMod p)` belongs to `finitePGroupClass p`. -/
theorem finitePGroupClass_ulift_zmod (p : ℕ) [Fact p.Prime] :
    finitePGroupClass.{u} p (ULift.{u} (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨Finite.of_equiv (ZMod p) Equiv.ulift.symm, fun k ↦ ⟨1, ?_⟩⟩
  rw [← ofAdd_toAdd k, ← ofAdd_nsmul]
  rcases Multiplicative.toAdd k with ⟨x⟩
  have hulift : (p ^ 1) • (ULift.up x : ULift.{u} (ZMod p)) = 0 := by
    apply ULift.ext
    simp
  exact congrArg Multiplicative.ofAdd hulift

/-- For distinct primes `p ≠ q`, `ULift (ZMod q)` does not belong to `finitePGroupClass p`. -/
theorem not_finitePGroupClass_ulift_zmod_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) : ¬ finitePGroupClass.{u} p (ULift.{u} (ZMod q)) := by
  rintro ⟨_, hpG⟩
  have hq : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  obtain ⟨k, hk⟩ := hpG (Multiplicative.ofAdd (ULift.up (1 : ZMod q)))
  have hsmul : (p ^ k) • (1 : ZMod q) = 0 := by
    have hup : (p ^ k) • (ULift.up (1 : ZMod q) : ULift.{u} (ZMod q)) = 0 := by
      simpa [← ofAdd_nsmul] using hk
    exact congrArg ULift.down hup
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at hsmul
  exact hpq ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime).ne_one).mp
    ((Fact.out : q.Prime).dvd_of_dvd_pow hsmul))

/-- `ULift (ZMod 2)` is nontrivial and hence does not belong to `subsingletonClass`. -/
theorem not_subsingletonClass_ulift_zmod_two :
    ¬ subsingletonClass.{u} (ULift.{u} (ZMod 2)) := by
  intro h
  exact one_ne_zero (congrArg ULift.down (@Subsingleton.elim _ h ⟨1⟩ ⟨0⟩))

end StandardFormations

section FullProCTopology

/-- The full pro-`ℭ` subgroup family `𝒩_ℭ(G)` of an abelian group `G`, consisting of all
finite-index subgroups `N ≤ G` whose quotient `G ⧸ N` belongs to `ℭ`. -/
def proCSubgroups (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    Set (AddSubgroup G) :=
  { N | N.FiniteIndex ∧ ℭ (G ⧸ N) }

/-- Definitional unfolding of `AddCommGroup.proCSubgroups`. -/
theorem proCSubgroups_def (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    proCSubgroups ℭ G = { N | N.FiniteIndex ∧ ℭ (G ⧸ N) } := by rfl

@[simp, grind =]
theorem mem_proCSubgroups_iff {ℭ : GroupClass.{u}} {G : Type u} [AddCommGroup G]
    {N : AddSubgroup G} :
    N ∈ proCSubgroups ℭ G ↔ N.FiniteIndex ∧ ℭ (G ⧸ N) := Iff.rfl

/-- When `ℭ` is a formation of finite abelian groups, finiteness of `G ⧸ N` is automatic from
`ℭ (G ⧸ N)`, so `N ∈ proCSubgroups ℭ G` is equivalent to `ℭ (G ⧸ N)`. -/
theorem mem_proCSubgroups_iff_quotient {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {N : AddSubgroup G} :
    N ∈ proCSubgroups ℭ G ↔ ℭ (G ⧸ N) := by
  rw [mem_proCSubgroups_iff]
  refine ⟨And.right, fun h ↦ ?_⟩
  have : Finite (G ⧸ N) := IsFiniteFormation.finite_of_mem h
  exact ⟨AddSubgroup.finiteIndex_of_finite_quotient, h⟩

/-- For `allFiniteClass`, `proCSubgroups allFiniteClass G` is the set of all finite-index
subgroups of `G`. -/
theorem mem_proCSubgroups_allFiniteClass_iff {G : Type u} [AddCommGroup G]
    {N : AddSubgroup G} :
    N ∈ proCSubgroups allFiniteClass G ↔ N.FiniteIndex := by
  rw [mem_proCSubgroups_iff, allFiniteClass_apply, and_iff_left_iff_imp]
  intro _; infer_instance

/-- For `subsingletonClass`, `proCSubgroups subsingletonClass G` consists solely of `⊤`. -/
theorem mem_proCSubgroups_subsingletonClass_iff {G : Type u} [AddCommGroup G]
    {N : AddSubgroup G} :
    N ∈ proCSubgroups subsingletonClass G ↔ N = ⊤ := by
  rw [mem_proCSubgroups_iff_quotient, subsingletonClass_apply, QuotientAddGroup.subsingleton_iff]

/-- The improper subgroup `⊤` belongs to `proCSubgroups ℭ G` for every formation `ℭ` of finite
abelian groups. -/
theorem top_mem_proCSubgroups (ℭ : GroupClass.{u}) [IsFiniteFormation ℭ]
    (G : Type u) [AddCommGroup G] :
    (⊤ : AddSubgroup G) ∈ proCSubgroups ℭ G := by
  have : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  exact ⟨inferInstance, IsFiniteFormation.of_subsingleton (G ⧸ (⊤ : AddSubgroup G))⟩

/-- Binary intersections preserve membership in `proCSubgroups ℭ G` when `ℭ` is a formation of
finite abelian groups. -/
theorem inf_mem_proCSubgroups {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {N₁ N₂ : AddSubgroup G}
    (h₁ : N₁ ∈ proCSubgroups ℭ G) (h₂ : N₂ ∈ proCSubgroups ℭ G) :
    N₁ ⊓ N₂ ∈ proCSubgroups ℭ G := by
  have : N₁.FiniteIndex := h₁.1
  have : N₂.FiniteIndex := h₂.1
  exact ⟨inferInstance, IsFiniteFormation.inter_mem_of_quotient_mem h₁.2 h₂.2⟩

/-- Upward saturation of `proCSubgroups ℭ G`: if `N ∈ proCSubgroups ℭ G` and `N ≤ H`, then
`H ∈ proCSubgroups ℭ G`. -/
theorem mem_proCSubgroups_of_le {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {N H : AddSubgroup G}
    (hN : N ∈ proCSubgroups ℭ G) (hle : N ≤ H) :
    H ∈ proCSubgroups ℭ G := by
  have : N.FiniteIndex := hN.1
  refine ⟨AddSubgroup.finiteIndex_of_le hle, ?_⟩
  let φ : (G ⧸ N) →+ (G ⧸ H) :=
    QuotientAddGroup.lift N (QuotientAddGroup.mk' H) fun x hx ↦
      (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    exact ⟨QuotientAddGroup.mk' N x, rfl⟩
  exact IsFiniteFormation.of_surjective φ hsurj hN.2

/-- For every formation `ℭ` of finite abelian groups, `proCSubgroups ℭ G` is a filtered
finite-index subgroup family on `G`. -/
theorem isFilteredFiniteIndex_proCSubgroups (ℭ : GroupClass.{u}) [IsFiniteFormation ℭ]
    (G : Type u) [AddCommGroup G] :
    AddSubgroup.IsFilteredFiniteIndex (proCSubgroups ℭ G) :=
  AddSubgroup.isFilteredFiniteIndex_iff.mpr
    ⟨⟨⊤, top_mem_proCSubgroups ℭ G⟩, fun _ hN ↦ hN.1,
      fun _ h₁ _ h₂ ↦ ⟨_, inf_mem_proCSubgroups h₁ h₂, le_rfl⟩⟩

/-- The *full pro-`ℭ` topology* on an abelian group `G`, defined as the subgroup-basis topology
determined by `proCSubgroups ℭ G`. -/
@[instance_reducible]
def fullProCTopology (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    TopologicalSpace G :=
  AddSubgroup.profiniteTopology (proCSubgroups ℭ G)

/-- Definitional unfolding of `AddCommGroup.fullProCTopology`. -/
theorem fullProCTopology_def (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    fullProCTopology ℭ G = AddSubgroup.profiniteTopology (proCSubgroups ℭ G) := by rfl

/-- Equipped with `fullProCTopology ℭ G`, `G` is a topological additive group. -/
theorem isTopologicalAddGroup_fullProCTopology (ℭ : GroupClass.{u}) (G : Type u)
    [AddCommGroup G] : @IsTopologicalAddGroup G (fullProCTopology ℭ G) _ :=
  AddSubgroup.isTopologicalAddGroup_profiniteTopology (proCSubgroups ℭ G)

/-- When `ℭ` is a formation of finite abelian groups, the neighborhood filter of `0` in
`fullProCTopology ℭ G` has `proCSubgroups ℭ G` as a basis. -/
theorem nhds_zero_hasBasis_fullProCTopology (ℭ : GroupClass.{u}) [IsFiniteFormation ℭ]
    (G : Type u) [AddCommGroup G] :
    Filter.HasBasis (@nhds G (fullProCTopology ℭ G) 0) (· ∈ proCSubgroups ℭ G)
      (fun N ↦ (N : Set G)) :=
  AddSubgroup.nhds_zero_hasBasis_profiniteTopology (isFilteredFiniteIndex_proCSubgroups ℭ G)

/-- Open-set criterion for `fullProCTopology ℭ G` when `ℭ` is a formation of finite abelian
groups. -/
theorem isOpen_fullProCTopology_iff {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {U : Set G} :
    @IsOpen G (fullProCTopology ℭ G) U ↔
      ∀ x ∈ U, ∃ N ∈ proCSubgroups ℭ G, (x + ·) '' (N : Set G) ⊆ U :=
  AddSubgroup.isOpen_profiniteTopology_iff (isFilteredFiniteIndex_proCSubgroups ℭ G)

/-- For a formation `ℭ` of finite abelian groups, the open additive subgroups of
`(G, fullProCTopology ℭ G)` coincide with `proCSubgroups ℭ G`. -/
@[simp]
theorem isOpen_addSubgroup_fullProCTopology_iff {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {H : AddSubgroup G} :
    @IsOpen G (fullProCTopology ℭ G) (H : Set G) ↔ H ∈ proCSubgroups ℭ G := by
  rw [fullProCTopology_def,
    AddSubgroup.isOpen_addSubgroup_profiniteTopology_iff
      (isFilteredFiniteIndex_proCSubgroups ℭ G)]
  exact ⟨fun ⟨N, hN, hNH⟩ ↦ mem_proCSubgroups_of_le hN hNH, fun hH ↦ ⟨H, hH, le_rfl⟩⟩

/-- Cofinality criterion for the full pro-`ℭ` topology: if `𝒩` is a filtered finite-index family of
subgroups of `G` cofinal in `proCSubgroups ℭ G`, then `profiniteTopology 𝒩` equals
`fullProCTopology ℭ G`. -/
theorem profiniteTopology_eq_fullProCTopology {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : AddSubgroup.IsFilteredFiniteIndex 𝒩)
    (hcof : AddSubgroup.IsCofinalIn 𝒩 (proCSubgroups ℭ G)) :
    AddSubgroup.profiniteTopology 𝒩 = fullProCTopology ℭ G :=
  AddSubgroup.profiniteTopology_eq_of_isCofinalIn h𝒩
    (isFilteredFiniteIndex_proCSubgroups ℭ G) hcof

end FullProCTopology

end AddCommGroup
