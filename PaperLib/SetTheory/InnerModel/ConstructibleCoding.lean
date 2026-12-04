module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenCondensation
import PaperLib.SetTheory.CumulativeHierarchy.Ackermann

/-!
# $\Delta_0$-Stage Coding and Level Bounds for the Constructible Hierarchy

Formalizes internal set-theoretic coding and $\Delta_0$-definability for Gödel's constructible
hierarchy recursion `α ↦ L_α = ZFSet.constructible α` over `ZFSet.{u}` under standard Lean axioms:

1. **Hereditarily finite equality & $\omega$ characterization**: $\Delta_0$-definability of
   equality against any `a ∈ L_ω` (`ZFSet.isD0_eq_of_mem_constructible_omega0`) and of `ZFSet.omega`
   (`ZFSet.IsOmega`, `ZFSet.isD0_isOmega`, `ZFSet.isOmega_iff`).
2. **Stage bounds for syntax and satisfaction**: explicit level memberships `formSeq ∈ L_{ω+7}`,
   `formAll ∈ L_{ω+8}`, `finSeqs L_ξ ∈ L_{max ω ξ + 4}`, and `satTable L_ξ ∈ L_{max ω ξ + 11}`.
3. **Constructible recursion witness `lFullSeq`**: the finite-graph witness `lFullSeq α` recording
   `(ξ, (L_ξ, finSeqs L_ξ, satTable L_ξ))` for all `ξ ≤ α`, its $\Delta_0$-characterization
   (`ZFSet.IsLFullSeq`, `ZFSet.isD0_isLFullSeq`, `ZFSet.isLFullSeq_iff`), membership predicate
   (`ZFSet.InLStage`, `ZFSet.isD0_inLStage`, `ZFSet.inLStage_iff`), and level bound
   `lFullSeq α ∈ L_{max ω α + 21}`.

## Main declarations

* `ZFSet.natZF_mem_constructible`, `ZFSet.isD0_eq_of_mem_constructible_omega0`
* `ZFSet.IsOmega`, `ZFSet.isOmega_def`, `ZFSet.isD0_isOmega`, `ZFSet.isOmega_iff`
* `ZFSet.IsFinSeqW`, `ZFSet.isFinSeqW_def`, `ZFSet.IsFormZero`, `ZFSet.isFormZero_def`,
  `ZFSet.IsFormStep`, `ZFSet.isFormStep_def`
* `ZFSet.IsFormSeq`, `ZFSet.isFormSeq_def`, `ZFSet.isD0_isFormSeq`, `ZFSet.isFormSeq_iff`
* `ZFSet.IsFormAll`, `ZFSet.isFormAll_def`, `ZFSet.isD0_isFormAll`, `ZFSet.isFormAll_iff`
* `ZFSet.IsSatStep`, `ZFSet.isSatStep_def`, `ZFSet.IsSatSeq`, `ZFSet.isSatSeq_def`,
  `ZFSet.IsDefStep`, `ZFSet.isDefStep_def`
* `ZFSet.formSeq_mem_constructible_omega0_add_seven`,
  `ZFSet.formAll_mem_constructible_omega0_add_eight`
* `ZFSet.finSeqs_mem_constructible_add_four`, `ZFSet.satTable_mem_constructible_add_eleven`
* `ZFSet.lFullSeq`, `ZFSet.lFullSeq_def`, `ZFSet.mem_lFullSeq_iff`
* `ZFSet.IsLFullSeq`, `ZFSet.isLFullSeq_def`, `ZFSet.isD0_isLFullSeq`, `ZFSet.isLFullSeq_iff`
* `ZFSet.lFullSeq_mem_constructible_add`
* `ZFSet.InLStage`, `ZFSet.inLStage_def`, `ZFSet.isD0_inLStage`, `ZFSet.inLStage_iff`
-/

public section

universe u

open scoped FirstOrder Ordinal
open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Ordinal Arithmetic and Constructible Closure Helpers -/

private lemma omega0_le_of_isSuccLimit {β : Ordinal.{u}} (hβ : IsSuccLimit β) :
    Ordinal.omega0 ≤ β := by
  by_contra! hlt; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
  rcases n with _ | k
  · exact hβ.ne_bot Nat.cast_zero
  · exact Order.not_isSuccLimit_succ k (by simp [Nat.cast_succ] at hβ)

private lemma isSuccLimit_add_nat_lt {β γ : Ordinal.{u}} (hβ : IsSuccLimit β)
    (hγ : γ < β) (k : ℕ) : γ + (k : Ordinal.{u}) < β := by
  induction k with
  | zero => simpa using hγ
  | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hβ.add_one_lt ih

private lemma add_nat_le (α : Ordinal.{u}) {m n : ℕ} (h : m ≤ n) :
    α + (m : Ordinal.{u}) ≤ α + (n : Ordinal.{u}) := add_le_add le_rfl (Nat.cast_le.mpr h)

private lemma add_nat_lt (α : Ordinal.{u}) {m n : ℕ} (h : m < n) :
    α + (m : Ordinal.{u}) < α + (n : Ordinal.{u}) :=
  (add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr h)

private lemma lt_add_nat (α : Ordinal.{u}) {n : ℕ} (hn : 0 < n) : α < α + (n : Ordinal.{u}) := by
  simpa using add_nat_lt α hn

private lemma omega0_add_nat_le {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) {m n : ℕ}
    (h : m ≤ n) : Ordinal.omega0 + (m : Ordinal.{u}) ≤ α + (n : Ordinal.{u}) :=
  add_le_add hα (Nat.cast_le.mpr h)

/-- Every finite von Neumann ordinal `natZF n` lies in `constructible α` whenever `ω ≤ α`. -/
theorem natZF_mem_constructible {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) (n : ℕ) :
    natZF.{u} n ∈ constructible α := by
  rw [natZF_def, toZFSet_mem_constructible_iff]; exact (Ordinal.natCast_lt_omega0 n).trans_le hα

private lemma pair_mem_constructible_add_nat {α : Ordinal.{u}} {k : ℕ} {x y : ZFSet.{u}}
    (hx : x ∈ constructible (α + (k : Ordinal.{u})))
    (hy : y ∈ constructible (α + (k : Ordinal.{u}))) :
    pair x y ∈ constructible (α + ((k + 2 : ℕ) : Ordinal.{u})) := by
  have h1 := pair_mem_constructible_add_two hx hy
  rwa [add_assoc, add_assoc, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add] at h1

private lemma finite_subset_mem_constructible_add_nat {α : Ordinal.{u}} {k : ℕ} {s : ZFSet.{u}}
    (hsub : s ⊆ constructible (α + (k : Ordinal.{u}))) (hfin : (s : Set ZFSet.{u}).Finite) :
    s ∈ constructible (α + ((k + 1 : ℕ) : Ordinal.{u})) := by
  rw [Nat.cast_succ, ← add_assoc, constructible_add_one]
  exact mem_definablePowerset_of_subset_of_finite hsub hfin

private lemma finPairUnion_mem_constructible_add_nat {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {k₀ n : ℕ} {f : Fin n → ZFSet.{u}}
    (hf : ∀ i : Fin n, f i ∈ constructible (α + (k₀ : Ordinal.{u}))) :
    (⋃ i : Fin n, ({pair (natZF i.1) (f i)} : ZFSet.{u})) ∈
      constructible (α + ((k₀ + 3 : ℕ) : Ordinal.{u})) := by
  let U : ZFSet.{u} := ⋃ i : Fin n, ({pair (natZF i.1) (f i)} : ZFSet.{u})
  have hsub : U ⊆ constructible (α + ((k₀ + 2 : ℕ) : Ordinal.{u})) := fun p hp ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp; rw [mem_singleton.mp hi]
    exact pair_mem_constructible_add_nat
      (constructible_subset_of_le le_self_add (natZF_mem_constructible hα i.1)) (hf i)
  have hEq : (U : Set ZFSet.{u}) = Set.range (fun i : Fin n ↦ pair (natZF i.1) (f i)) := by
    ext p; simp only [SetLike.mem_coe, U, mem_iUnion, mem_singleton, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  exact finite_subset_mem_constructible_add_nat hsub (hEq ▸ Set.finite_range _)

private lemma sep_mem_constructible_add_nat {α : Ordinal.{u}} {k m : ℕ}
    {P : (Fin (m + 1) → ZFSet.{u}) → Prop} (hP : IsD0 (m + 1) P)
    (ps : Fin m → constructible (α + (k : Ordinal.{u}))) :
    (constructible (α + (k : Ordinal.{u}))).sep
        (fun z ↦ P (Fin.cons z (fun i ↦ (ps i).1))) ∈
      constructible (α + ((k + 1 : ℕ) : Ordinal.{u})) := by
  rw [Nat.cast_succ, ← add_assoc, constructible_add_one, mem_definablePowerset_iff_boundedFormula]
  refine ⟨sep_subset, ?_⟩; obtain ⟨φ, hφD0, hφR⟩ := hP
  let S : ZFClass.{u} := (constructible (α + (k : Ordinal.{u})) : ZFClass.{u})
  let g : Fin (m + 1) → S ⊕ Fin 1 := Fin.cases (Sum.inr 0) (fun i ↦ Sum.inl (ps i))
  have htr := ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_constructible (α + k))
  refine ⟨BoundedFormula.relabel g φ, fun z ↦ (mem_sep.trans (and_iff_right z.2)).trans ?_⟩
  have h1 : (BoundedFormula.relabel g φ).Realize id ![z] ↔
      BoundedFormula.Realize φ (Fin.cons z ps) Fin.elim0 := by
    rw [BoundedFormula.realize_relabel]
    have harg : (Sum.elim id (![z] ∘ Fin.castAdd 0) ∘ g) = Fin.cons z ps :=
      funext fun j ↦ by cases j using Fin.cases <;> rfl
    exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) harg (Subsingleton.elim _ _))
  have h2 := hφD0.realize_subtype_iff htr (Fin.cons z ps) Fin.elim0
  have hval : Subtype.val ∘ Fin.cons z ps = Fin.cons z.1 (fun i ↦ (ps i).1) :=
    funext fun j ↦ by cases j using Fin.cases <;> rfl
  rw [hval, (funext fun i ↦ i.elim0 : Subtype.val ∘ (Fin.elim0 : Fin 0 → S) = Fin.elim0)] at h2
  exact ((hφR (Fin.cons z.1 (fun i ↦ (ps i).1))).trans h2).trans h1.symm

private lemma isOrdinal_exists_toZFSet {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    ∃ α : Ordinal.{u}, x = α.toZFSet := ⟨x.rank, hx.toZFSet_rank_eq.symm⟩

/-! ### 2. Hereditarily Finite Equality and $\Delta_0$ Characterization of $\omega$ -/

/-- Every hereditarily finite set `a ∈ constructible ω` has a $\Delta_0$-definable equality
predicate `x = a`. -/
theorem isD0_eq_of_mem_constructible_omega0 :
    ∀ a : ZFSet.{u}, a ∈ constructible (Ordinal.omega0 : Ordinal.{u}) →
      IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ xs 0 = a) := by
  intro a; induction a using ZFSet.mem_wf.induction with
  | _ a ih =>
    intro ha; rw [constructible_omega0, mem_vonNeumann] at ha
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp ha
    have haSub : (a : Set ZFSet.{u}) ⊆ (V_ (k : Ordinal.{u}) : Set ZFSet.{u}) := fun b hb ↦ by
      rw [SetLike.mem_coe, mem_vonNeumann, ← hk]; exact rank_lt_of_mem hb
    have haFin : Finite (a : Set ZFSet.{u}) :=
      @Finite.Set.subset _ _ _ (Finite.of_equiv _ (ackermannStageEquiv.{u} k)) haSub
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (a : Set ZFSet.{u})
    let f : Fin m → ZFSet.{u} := fun i ↦ (e.symm i).1
    have hih : ∀ i : Fin m, IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ xs 0 = f i) := fun i ↦
      ih (f i) (e.symm i).2 (constructible_omega0.symm ▸
        mem_vonNeumann.mpr ((rank_lt_of_mem (e.symm i).2).trans ha))
    refine ((IsD0.bdAll (n := 1) 0 (IsD0.finEx fun i ↦ (hih i).relabel ![0])).and
      (IsD0.finAll fun i ↦ IsD0.bdEx (n := 1) 0 ((hih i).relabel ![0]))).congr fun xs ↦
      ⟨fun heq ↦ heq ▸ ⟨fun w hw ↦ ⟨e ⟨w, hw⟩, by simp [f]⟩,
        fun i ↦ ⟨f i, (e.symm i).2, rfl⟩⟩, fun ⟨hl, hr⟩ ↦ ZFSet.ext fun w ↦
        ⟨fun hw ↦ let ⟨i, hwi⟩ := hl w hw; (show w = f i from hwi) ▸ (e.symm i).2,
          fun hw ↦ let ⟨_, hw', hww'⟩ := hr (e ⟨w, hw⟩)
            (show f (e ⟨w, hw⟩) = w by simp [f]) ▸ hww' ▸ hw'⟩⟩

/-- $\Delta_0$-predicate characterizing `ZFSet.omega` among transitive classes: `w` is an
ordinal containing `∅`, closed under successor `y ↦ insert y y`, whose nonzero elements are all
successors. -/
def IsOmega (w : ZFSet.{u}) : Prop :=
  w.IsOrdinal ∧ (∃ a ∈ w, a = ∅) ∧
    (∀ y ∈ w, ∃ b ∈ w, b = insert y y) ∧ (∀ y ∈ w, y = ∅ ∨ ∃ z ∈ y, y = insert z z)

/-- Definitional unfolding of `ZFSet.IsOmega`. -/
theorem isOmega_def (w : ZFSet.{u}) :
    IsOmega w = (w.IsOrdinal ∧ (∃ a ∈ w, a = ∅) ∧
      (∀ y ∈ w, ∃ b ∈ w, b = insert y y) ∧ (∀ y ∈ w, y = ∅ ∨ ∃ z ∈ y, y = insert z z)) := by
  rfl

/-- `ZFSet.IsOmega` is $\Delta_0$-definable. -/
theorem isD0_isOmega : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ IsOmega (xs 0)) :=
  isD0_isOrdinal.and <| (IsD0.bdEx (n := 1) 0 (isD0_eq_empty.relabel ![0])).and <|
    (IsD0.bdAll (n := 1) 0 <| IsD0.bdEx (n := 2) 1 <| isD0_eq_insert.relabel ![0, 1, 1]).and
    (IsD0.bdAll (n := 1) 0 <| (isD0_eq_empty.relabel ![0]).or <|
      IsD0.bdEx (n := 2) 0 (isD0_eq_insert.relabel ![1, 0, 0]))

/-- `ZFSet.IsOmega w` characterizes `w = ZFSet.omega` uniquely. -/
@[simp]
theorem isOmega_iff {w : ZFSet.{u}} : IsOmega w ↔ w = ZFSet.omega := by
  constructor
  · rintro ⟨hord, ⟨_, h0, rfl⟩, hsucc, hpred⟩; obtain ⟨α, rfl⟩ := isOrdinal_exists_toZFSet hord
    have hnat : ∀ n : ℕ, (n : Ordinal.{u}) < α := fun n ↦ by
      induction n with
      | zero => simpa using Ordinal.toZFSet_mem_toZFSet_iff.mp (Ordinal.toZFSet_zero ▸ h0)
      | succ k ih =>
        obtain ⟨_, hb, rfl⟩ := hsucc _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ih)
        rw [← toZFSet_add_one_eq_insert, Ordinal.toZFSet_mem_toZFSet_iff] at hb
        simpa [Nat.cast_succ] using hb
    rcases eq_or_lt_of_le (Ordinal.omega0_le.mpr fun n ↦ (hnat n).le) with rfl | hlt
    · exact omega_eq_toZFSet_omega0.symm
    · rcases hpred _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) with h0' | ⟨z, hz, heq⟩
      · exact (Ordinal.omega0_pos.ne'
          (Ordinal.toZFSet_injective (h0'.trans Ordinal.toZFSet_zero.symm))).elim
      · obtain ⟨β, rfl⟩ := isOrdinal_exists_toZFSet ((isOrdinal_toZFSet Ordinal.omega0).mem hz)
        rw [← toZFSet_add_one_eq_insert] at heq
        exact (Order.not_isSuccLimit_succ β (Order.succ_eq_add_one β ▸
          Ordinal.toZFSet_injective heq ▸ Ordinal.isSuccLimit_omega0)).elim
  · rintro rfl; refine ⟨isOrdinal_omega, ⟨∅, ?_, rfl⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [omega_eq_toZFSet_omega0, ← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.omega0_pos
    · obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hy
      exact ⟨insert (natZF n) (natZF n), (natZF_succ n).symm ▸ natZF_mem_omega _, rfl⟩
    · obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hy; rcases n with _ | k
      · exact Or.inl natZF_zero
      · exact Or.inr ⟨natZF k, natZF_mem_natZF_iff.mpr (Nat.lt_succ_self k), natZF_succ k⟩

/-! ### 3. Internal Stage Coding of Formula Codes and Satisfaction Tables -/

/-- Relativized finite-sequence predicate `IsFinSeqW w n u s`, parameterized by a witness set `w`
for `ZFSet.omega`. -/
def IsFinSeqW (w n u s : ZFSet.{u}) : Prop :=
  n ∈ w ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
  (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
  (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)

/-- Definitional unfolding of `ZFSet.IsFinSeqW`. -/
theorem isFinSeqW_def (w n u s : ZFSet.{u}) :
    IsFinSeqW w n u s = (n ∈ w ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
      (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
      (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) := by rfl

private lemma isD0_isFinSeqW :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsFinSeqW (xs 0) (xs 1) (xs 2) (xs 3)) := isD0_isFinSeq

private lemma isFinSeqW_omega_iff {n u s : ZFSet.{u}} :
    IsFinSeqW ZFSet.omega n u s ↔ IsFinSeq n u s := by rw [isFinSeq_def]; rfl

private def InFormStage : ℕ → ZFSet.{u} → ZFSet.{u} → Prop
  | 0 => fun w c ↦ (∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∨
      (∃ t pl, c = pair t pl ∧ (t = natZF 1 ∨ t = natZF 2) ∧ ∃ i ∈ w, ∃ j ∈ w, pl = pair i j)
  | h + 1 => fun w c ↦ InFormStage h w c ∨ (∃ t pl, c = pair t pl ∧ t = natZF 3 ∧
        ∃ c₁ c₂, pl = pair c₁ c₂ ∧ InFormStage h w c₁ ∧ InFormStage h w c₂) ∨
      (∃ t c₁, c = pair t c₁ ∧ t = natZF 4 ∧ InFormStage h w c₁)

private lemma isD0_inFormStage (h : ℕ) :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ InFormStage h (xs 0) (xs 1)) := by
  induction h with
  | zero => exact (IsD0.bdEx_eq_pair (n := 2) 1 <|
      ((isD0_eq_natZF 0).relabel ![0]).and (isD0_eq_empty.relabel ![1])).or <|
    IsD0.bdEx_eq_pair (n := 2) 1 <| (((isD0_eq_natZF 1).relabel ![0]).or
      ((isD0_eq_natZF 2).relabel ![0])).and <| IsD0.bdEx 2 <| IsD0.bdEx 3 <|
      isD0_eq_pair.relabel ![3, 1, 0]
  | succ h ih => exact ih.or <| (IsD0.bdEx_eq_pair (n := 2) 1 <|
      ((isD0_eq_natZF 3).relabel ![0]).and <| IsD0.bdEx_eq_pair 1
      ((ih.relabel ![4, 0]).and (ih.relabel ![4, 1]))).or <|
    IsD0.bdEx_eq_pair (n := 2) 1 <| ((isD0_eq_natZF 4).relabel ![0]).and (ih.relabel ![2, 1])

private lemma mem_formStage_zero_iff {c : ZFSet.{u}} :
    c ∈ formStage.{u} 0 ↔ c = pair (natZF 0) ∅ ∨ ∃ i ∈ ZFSet.omega, ∃ j ∈ ZFSet.omega,
      c = pair (natZF 1) (pair i j) ∨ c = pair (natZF 2) (pair i j) := by
  simp only [formStage_zero, mem_union, mem_singleton, mem_prod]; constructor
  · rintro ((hbot | ⟨t, ht, pl, hpl, rfl⟩) | ⟨t, ht, pl, hpl, rfl⟩)
    · exact Or.inl hbot
    · obtain ⟨i, hi, j, hj, rfl⟩ := hpl; exact Or.inr ⟨i, hi, j, hj, Or.inl (ht ▸ rfl)⟩
    · obtain ⟨i, hi, j, hj, rfl⟩ := hpl; exact Or.inr ⟨i, hi, j, hj, Or.inr (ht ▸ rfl)⟩
  · rintro (hbot | ⟨i, hi, j, hj, rfl | rfl⟩)
    exacts [Or.inl (Or.inl hbot), Or.inl (Or.inr ⟨_, rfl, _, ⟨i, hi, j, hj, rfl⟩, rfl⟩),
      Or.inr ⟨_, rfl, _, ⟨i, hi, j, hj, rfl⟩, rfl⟩]

private lemma mem_formStage_succ_iff {h : ℕ} {c : ZFSet.{u}} :
    c ∈ formStage.{u} (h + 1) ↔ c ∈ formStage h ∨
      (∃ c₁ ∈ formStage h, ∃ c₂ ∈ formStage h, c = pair (natZF 3) (pair c₁ c₂)) ∨
      (∃ c₁ ∈ formStage h, c = pair (natZF 4) c₁) := by
  simp only [formStage_succ, mem_union, mem_prod, mem_singleton]; constructor
  · rintro ((hA | ⟨t, ht, pl, hpl, rfl⟩) | ⟨t, ht, c₁, h1, rfl⟩)
    · exact Or.inl hA
    · obtain ⟨c₁, h1, c₂, h2, rfl⟩ := hpl; exact Or.inr (Or.inl ⟨c₁, h1, c₂, h2, ht ▸ rfl⟩)
    · exact Or.inr (Or.inr ⟨c₁, h1, ht ▸ rfl⟩)
  · rintro (hA | ⟨c₁, h1, c₂, h2, rfl⟩ | ⟨c₁, h1, rfl⟩)
    exacts [Or.inl (Or.inl hA), Or.inl (Or.inr ⟨_, rfl, _, ⟨c₁, h1, c₂, h2, rfl⟩, rfl⟩),
      Or.inr ⟨_, rfl, c₁, h1, rfl⟩]

private lemma inFormStage_iff (h : ℕ) (c : ZFSet.{u}) :
    InFormStage h ZFSet.omega c ↔ c ∈ formStage.{u} h := by
  induction h generalizing c with
  | zero =>
    rw [InFormStage, mem_formStage_zero_iff]; constructor
    · rintro (⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl | rfl, i, hi, j, hj, rfl⟩)
      exacts [Or.inl rfl, Or.inr ⟨i, hi, j, hj, Or.inl rfl⟩, Or.inr ⟨i, hi, j, hj, Or.inr rfl⟩]
    · rintro (rfl | ⟨i, hi, j, hj, rfl | rfl⟩)
      exacts [Or.inl ⟨natZF 0, ∅, rfl, rfl, rfl⟩,
        Or.inr ⟨natZF 1, pair i j, rfl, Or.inl rfl, i, hi, j, hj, rfl⟩,
        Or.inr ⟨natZF 2, pair i j, rfl, Or.inr rfl, i, hi, j, hj, rfl⟩]
  | succ h ih =>
    rw [InFormStage, mem_formStage_succ_iff]; constructor
    · rintro (hA | ⟨_, _, rfl, rfl, c₁, c₂, rfl, h1, h2⟩ | ⟨_, c₁, rfl, rfl, h1⟩)
      exacts [Or.inl ((ih c).mp hA), Or.inr (Or.inl ⟨c₁, (ih c₁).mp h1, c₂, (ih c₂).mp h2, rfl⟩),
        Or.inr (Or.inr ⟨c₁, (ih c₁).mp h1, rfl⟩)]
    · rintro (hA | ⟨c₁, h1, c₂, h2, rfl⟩ | ⟨c₁, h1, rfl⟩)
      exacts [Or.inl ((ih c).mpr hA),
        Or.inr (Or.inl ⟨_, _, rfl, rfl, c₁, c₂, rfl, (ih c₁).mpr h1, (ih c₂).mpr h2⟩),
        Or.inr (Or.inr ⟨natZF 4, c₁, rfl, rfl, (ih c₁).mpr h1⟩)]

/-- $\Delta_0$-predicate asserting that `A` is the atomic formula code stage `formStage 0` relative
to `w = ZFSet.omega`. -/
def IsFormZero (w A : ZFSet.{u}) : Prop :=
  (∀ c ∈ A, (∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∨ (∃ t pl, c = pair t pl ∧
    (t = natZF 1 ∨ t = natZF 2) ∧ ∃ i j, pl = pair i j ∧ i ∈ w ∧ j ∈ w)) ∧
  (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∧
  (∀ i ∈ w, ∀ j ∈ w, (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 1 ∧ pl = pair i j) ∧
    (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 2 ∧ pl = pair i j))

/-- Definitional unfolding of `ZFSet.IsFormZero`. -/
theorem isFormZero_def (w A : ZFSet.{u}) :
    IsFormZero w A = ((∀ c ∈ A, (∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∨
      (∃ t pl, c = pair t pl ∧ (t = natZF 1 ∨ t = natZF 2) ∧
        ∃ i j, pl = pair i j ∧ i ∈ w ∧ j ∈ w)) ∧
      (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∧
      (∀ i ∈ w, ∀ j ∈ w, (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 1 ∧ pl = pair i j) ∧
        (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 2 ∧ pl = pair i j))) := by rfl

private lemma isD0_isFormZero :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsFormZero (xs 0) (xs 1)) :=
  (IsD0.bdAll (n := 2) 1 <| (IsD0.bdEx_eq_pair 0
      (((isD0_eq_natZF 0).relabel ![0]).and (isD0_eq_empty.relabel ![1]))).or <|
    IsD0.bdEx_eq_pair 0 <| (((isD0_eq_natZF 1).relabel ![0]).or
      ((isD0_eq_natZF 2).relabel ![0])).and <|
      IsD0.bdEx_eq_pair 1 ((IsD0.of_mem 0 5).and (IsD0.of_mem 1 5))).and <|
  (IsD0.bdEx (n := 2) 1 <| IsD0.bdEx_eq_pair 0
    (((isD0_eq_natZF 0).relabel ![0]).and (isD0_eq_empty.relabel ![1]))).and <|
  (IsD0.bdAll (n := 2) 0 <| IsD0.bdAll (n := 3) 1 <|
    (IsD0.bdEx (n := 4) 3 <| IsD0.bdEx_eq_pair 0 <|
      ((isD0_eq_natZF 1).relabel ![0]).and (isD0_eq_pair.relabel ![1, 4, 3])).and <|
    (IsD0.bdEx (n := 4) 3 <| IsD0.bdEx_eq_pair 0 <|
      ((isD0_eq_natZF 2).relabel ![0]).and (isD0_eq_pair.relabel ![1, 4, 3])))

private lemma isFormZero_iff {A : ZFSet.{u}} : IsFormZero ZFSet.omega A ↔ A = formStage 0 := by
  constructor
  · rintro ⟨hsub, ⟨_, hc0, _, _, rfl, rfl, rfl⟩, hat⟩; ext c; rw [mem_formStage_zero_iff]
    refine ⟨fun hc ↦ ?_, fun h ↦ ?_⟩
    · rcases hsub c hc with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl | rfl, i, j, rfl, hi, hj⟩
      exacts [Or.inl rfl, Or.inr ⟨i, hi, j, hj, Or.inl rfl⟩, Or.inr ⟨i, hi, j, hj, Or.inr rfl⟩]
    · rcases h with rfl | ⟨i, hi, j, hj, rfl | rfl⟩
      · exact hc0
      · obtain ⟨_, hc', _, _, rfl, rfl, rfl⟩ := (hat i hi j hj).1; exact hc'
      · obtain ⟨_, hc', _, _, rfl, rfl, rfl⟩ := (hat i hi j hj).2; exact hc'
  · rintro rfl; refine ⟨fun c hc ↦ ?_, ⟨codeBot, codeBot_mem_formStage_zero, natZF 0, ∅, rfl, rfl,
      rfl⟩, fun i hi j hj ↦ ?_⟩
    · rcases mem_formStage_zero_iff.mp hc with rfl | ⟨i, hi, j, hj, rfl | rfl⟩; exacts
        [Or.inl ⟨natZF 0, ∅, rfl, rfl, rfl⟩, Or.inr ⟨natZF 1, pair i j, rfl, Or.inl rfl, i, j,
          rfl, hi, hj⟩, Or.inr ⟨natZF 2, pair i j, rfl, Or.inr rfl, i, j, rfl, hi, hj⟩]
    · obtain ⟨ii, rfl⟩ := mem_omega_iff_natZF.mp hi; obtain ⟨jj, rfl⟩ := mem_omega_iff_natZF.mp hj
      exact ⟨⟨codeEq ii jj, codeEq_mem_formStage_zero ii jj, natZF 1, _, rfl, rfl, rfl⟩,
        ⟨codeMem ii jj, codeMem_mem_formStage_zero ii jj, natZF 2, _, rfl, rfl, rfl⟩⟩

/-- $\Delta_0$-predicate asserting that `B` is the formula-stage successor step of `A` obtained by
closing under implication and universal quantification codes. -/
def IsFormStep (A B : ZFSet.{u}) : Prop :=
  (∀ c ∈ B, c ∈ A ∨ (∃ t pl, c = pair t pl ∧ t = natZF 3 ∧
      ∃ c₁ c₂, pl = pair c₁ c₂ ∧ c₁ ∈ A ∧ c₂ ∈ A) ∨
    (∃ t c₁, c = pair t c₁ ∧ t = natZF 4 ∧ c₁ ∈ A)) ∧ (∀ c ∈ A, c ∈ B) ∧
  (∀ c₁ ∈ A, ∀ c₂ ∈ A, ∃ c ∈ B, ∃ t pl, c = pair t pl ∧ t = natZF 3 ∧ pl = pair c₁ c₂) ∧
  (∀ c₁ ∈ A, ∃ c ∈ B, ∃ t d, c = pair t d ∧ t = natZF 4 ∧ d = c₁)

/-- Definitional unfolding of `ZFSet.IsFormStep`. -/
theorem isFormStep_def (A B : ZFSet.{u}) :
    IsFormStep A B = ((∀ c ∈ B, c ∈ A ∨ (∃ t pl, c = pair t pl ∧ t = natZF 3 ∧
        ∃ c₁ c₂, pl = pair c₁ c₂ ∧ c₁ ∈ A ∧ c₂ ∈ A) ∨
      (∃ t c₁, c = pair t c₁ ∧ t = natZF 4 ∧ c₁ ∈ A)) ∧ (∀ c ∈ A, c ∈ B) ∧
      (∀ c₁ ∈ A, ∀ c₂ ∈ A, ∃ c ∈ B, ∃ t pl, c = pair t pl ∧ t = natZF 3 ∧ pl = pair c₁ c₂) ∧
      (∀ c₁ ∈ A, ∃ c ∈ B, ∃ t d, c = pair t d ∧ t = natZF 4 ∧ d = c₁)) := by rfl

private lemma isD0_isFormStep :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsFormStep (xs 0) (xs 1)) :=
  (IsD0.bdAll (n := 2) 1 <| (IsD0.of_mem 0 1).or <| (IsD0.bdEx_eq_pair 0 <|
    ((isD0_eq_natZF 3).relabel ![0]).and <|
    IsD0.bdEx_eq_pair 1 ((IsD0.of_mem 0 5).and (IsD0.of_mem 1 5))).or <|
    (IsD0.bdEx_eq_pair 0 (((isD0_eq_natZF 4).relabel ![0]).and (IsD0.of_mem 1 3)))).and <|
  (IsD0.bdAll (n := 2) 0 (IsD0.of_mem 0 2)).and <|
  (IsD0.bdAll (n := 2) 0 <| IsD0.bdAll (n := 3) 1 <| IsD0.bdEx (n := 4) 3 <|
    IsD0.bdEx_eq_pair 0 <| ((isD0_eq_natZF 3).relabel ![0]).and
      (isD0_eq_pair.relabel ![1, 4, 3])).and <|
  (IsD0.bdAll (n := 2) 0 <| IsD0.bdEx (n := 3) 2 <|
    IsD0.bdEx_eq_pair 0 (((isD0_eq_natZF 4).relabel ![0]).and (IsD0.of_eq 1 3)))

private lemma isFormStep_iff {h : ℕ} {B : ZFSet.{u}} :
    IsFormStep (formStage h) B ↔ B = formStage (h + 1) := by
  constructor
  · rintro ⟨hsub, hinc, himp, hall⟩; ext c; rw [mem_formStage_succ_iff]; constructor
    · intro hc; rcases hsub c hc with hA | ⟨_, _, rfl, rfl, c₁, c₂, rfl, h1, h2⟩ | ⟨_, c₁, rfl,
        rfl, h1⟩
      exacts [Or.inl hA, Or.inr (Or.inl ⟨c₁, h1, c₂, h2, rfl⟩), Or.inr (Or.inr ⟨c₁, h1, rfl⟩)]
    · rintro (hA | ⟨c₁, h1, c₂, h2, rfl⟩ | ⟨c₁, h1, rfl⟩)
      · exact hinc c hA
      · obtain ⟨_, hc', _, _, rfl, rfl, rfl⟩ := himp c₁ h1 c₂ h2; exact hc'
      · obtain ⟨_, hc', _, _, rfl, rfl, rfl⟩ := hall c₁ h1; exact hc'
  · rintro rfl; refine ⟨fun c hc ↦ ?_, formStage_subset_succ h, fun c₁ h1 c₂ h2 ↦
      ⟨codeImp c₁ c₂, codeImp_mem_formStage_succ h1 h2, natZF 3, _, rfl, rfl, rfl⟩,
      fun c₁ h1 ↦ ⟨codeAll c₁, codeAll_mem_formStage_succ h1, natZF 4, c₁, rfl, rfl, rfl⟩⟩
    rcases mem_formStage_succ_iff.mp hc with hA | ⟨c₁, h1, c₂, h2, rfl⟩ | ⟨c₁, h1, rfl⟩
    exacts [Or.inl hA, Or.inr (Or.inl ⟨natZF 3, pair c₁ c₂, rfl, rfl, c₁, c₂, rfl, h1, h2⟩),
      Or.inr (Or.inr ⟨natZF 4, c₁, rfl, rfl, h1⟩)]

private noncomputable def natSeqPrefix (f : ℕ → ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  ⋃ h : Fin (k + 1), ({pair (natZF h.1) (f h.1)} : ZFSet.{u})

private lemma mem_natSeqPrefix_iff {f : ℕ → ZFSet.{u}} {k : ℕ} {p : ZFSet.{u}} :
    p ∈ natSeqPrefix f k ↔ ∃ h : ℕ, h ≤ k ∧ p = pair (natZF h) (f h) := by
  simp only [natSeqPrefix, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨h, e⟩ ↦ ⟨h.1, Nat.le_of_lt_succ h.2, e⟩, fun ⟨h, hk, e⟩ ↦ ⟨⟨h, by omega⟩, e⟩⟩

private lemma isNatSeq_iff_of_initSeg {f : ℕ → ZFSet.{u}} {D F : ZFSet.{u}}
    (hsub : ∀ x ∈ D, ∃ h : ℕ, x = natZF h)
    (hdown : ∀ h : ℕ, natZF.{u} (h + 1) ∈ D → natZF.{u} h ∈ D)
    {Step0 : ZFSet.{u} → Prop} {StepS : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h0 : ∀ A, Step0 A ↔ A = f 0)
    (hS : ∀ h B, StepS (natZF (h + 1)) (f h) B ↔ B = f (h + 1)) :
    ((∀ p ∈ F, ∃ k A, p = pair k A ∧ k ∈ D) ∧ (∀ k ∈ D, ∃ u v, pair u v ∈ F ∧ u = k) ∧
     (∀ k A₁, pair k A₁ ∈ F → ∀ k' A₂, pair k' A₂ ∈ F → k = k' → A₁ = A₂) ∧
     (∀ k A, pair k A ∈ F → k = ∅ → Step0 A) ∧
     (∀ k A, pair k A ∈ F → ∀ k' B, pair k' B ∈ F → k' = insert k k → StepS k' A B)) ↔
      (∀ p ∈ F, ∃ h : ℕ, natZF h ∈ D ∧ p = pair (natZF h) (f h)) ∧
      (∀ h : ℕ, natZF h ∈ D → pair (natZF h) (f h) ∈ F) := by
  constructor
  · rintro ⟨hdom, htot, hfun, hzero, hsucc⟩
    have hval : ∀ h : ℕ, natZF h ∈ D → pair (natZF h) (f h) ∈ F := fun h ↦ by
      induction h with
      | zero => intro h0D; obtain ⟨_, A, hp, rfl⟩ := htot _ h0D
                exact ((h0 A).mp (hzero _ A hp natZF_zero)) ▸ hp
      | succ h ih =>
        intro hsD; obtain ⟨_, B, hpB, rfl⟩ := htot _ hsD
        exact ((hS h B).mp (hsucc _ _ (ih (hdown h hsD)) _ _ hpB (natZF_succ h))) ▸ hpB
    refine ⟨fun p hp ↦ ?_, hval⟩; obtain ⟨j, A, rfl, hj⟩ := hdom p hp
    obtain ⟨h, rfl⟩ := hsub j hj; exact ⟨h, hj, congrArg _ (hfun _ A hp _ _ (hval h hj) rfl)⟩
  · rintro ⟨hdom, hval⟩; refine ⟨fun p hp ↦ let ⟨h, hh, e⟩ := hdom p hp; ⟨natZF h, f h, e, hh⟩,
      fun k hk ↦ let ⟨h, e⟩ := hsub k hk; ⟨natZF h, f h, e ▸ hval h (e ▸ hk), e.symm⟩,
      fun _ _ hp₁ _ _ hp₂ heq ↦ ?_, fun _ _ hp hk ↦ ?_, fun _ _ hp _ _ hp' hkk' ↦ ?_⟩
    · obtain ⟨_, _, h1⟩ := hdom _ hp₁; obtain ⟨_, _, h2⟩ := hdom _ hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1; obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [natZF_injective heq]
    · obtain ⟨_, _, h1⟩ := hdom _ hp; obtain ⟨rfl, rfl⟩ := pair_injective h1
      rw [natZF_injective (hk.trans natZF_zero.symm)]; exact (h0 _).mpr rfl
    · obtain ⟨h, _, h1⟩ := hdom _ hp; obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨_, _, h2⟩ := hdom _ hp'; obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [natZF_injective (hkk'.trans (natZF_succ h).symm)]; exact (hS h _).mpr rfl

private lemma isNatSeq_eq_prefix_iff {f : ℕ → ZFSet.{u}} {k : ℕ} {F : ZFSet.{u}}
    {Step0 : ZFSet.{u} → Prop} {StepS : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h0 : ∀ A, Step0 A ↔ A = f 0)
    (hS : ∀ h B, StepS (natZF (h + 1)) (f h) B ↔ B = f (h + 1)) :
    ((∀ p ∈ F, ∃ j A, p = pair j A ∧ j ∈ natZF (k + 1)) ∧
     (∀ j ∈ natZF (k + 1), ∃ u v, pair u v ∈ F ∧ u = j) ∧
     (∀ j A₁, pair j A₁ ∈ F → ∀ j' A₂, pair j' A₂ ∈ F → j = j' → A₁ = A₂) ∧
     (∀ j A, pair j A ∈ F → j = ∅ → Step0 A) ∧
     (∀ j A, pair j A ∈ F → ∀ j' B, pair j' B ∈ F → j' = insert j j → StepS j' A B)) ↔
      F = natSeqPrefix f k :=
  (isNatSeq_iff_of_initSeg (fun _ hx ↦ let ⟨h, _, hh⟩ := mem_natZF_iff.mp hx; ⟨h, hh⟩)
    (fun _ hh ↦ natZF_mem_natZF_iff.mpr (Nat.lt_of_succ_lt (natZF_mem_natZF_iff.mp hh)))
    h0 hS).trans ⟨fun ⟨h1, h2⟩ ↦ ZFSet.ext fun p ↦ Iff.trans
      ⟨fun hp ↦ let ⟨h, hh, e⟩ := h1 p hp; ⟨h, Nat.le_of_lt_succ (natZF_mem_natZF_iff.mp hh), e⟩,
        fun ⟨h, hk, e⟩ ↦ e ▸ h2 h (natZF_mem_natZF_iff.mpr (Nat.lt_succ_of_le hk))⟩
      mem_natSeqPrefix_iff.symm,
    fun h ↦ h ▸ ⟨fun _ hp ↦ let ⟨h, hk, e⟩ := mem_natSeqPrefix_iff.mp hp
        ⟨h, natZF_mem_natZF_iff.mpr (Nat.lt_succ_of_le hk), e⟩,
      fun h hh ↦ mem_natSeqPrefix_iff.mpr
        ⟨h, Nat.le_of_lt_succ (natZF_mem_natZF_iff.mp hh), rfl⟩⟩⟩

private lemma isNatSeq_eq_full_iff {f : ℕ → ZFSet.{u}} {S F : ZFSet.{u}}
    {Step0 : ZFSet.{u} → Prop} {StepS : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h0 : ∀ A, Step0 A ↔ A = f 0)
    (hS : ∀ h B, StepS (natZF (h + 1)) (f h) B ↔ B = f (h + 1))
    (hSm : ∀ p : ZFSet.{u}, p ∈ S ↔ ∃ h : ℕ, p = pair (natZF h) (f h)) :
    ((∀ p ∈ F, ∃ j A, p = pair j A ∧ j ∈ ZFSet.omega) ∧
     (∀ j ∈ ZFSet.omega, ∃ u v, pair u v ∈ F ∧ u = j) ∧
     (∀ j A₁, pair j A₁ ∈ F → ∀ j' A₂, pair j' A₂ ∈ F → j = j' → A₁ = A₂) ∧
     (∀ j A, pair j A ∈ F → j = ∅ → Step0 A) ∧
     (∀ j A, pair j A ∈ F → ∀ j' B, pair j' B ∈ F → j' = insert j j → StepS j' A B)) ↔
      F = S :=
  (isNatSeq_iff_of_initSeg (fun _ hx ↦ mem_omega_iff_natZF.mp hx)
    (fun h _ ↦ natZF_mem_omega h) h0 hS).trans ⟨fun ⟨h1, h2⟩ ↦ ZFSet.ext fun p ↦ Iff.trans
      ⟨fun hp ↦ let ⟨h, _, e⟩ := h1 p hp; ⟨h, e⟩, fun ⟨h, e⟩ ↦ e ▸ h2 h (natZF_mem_omega h)⟩
      (hSm p).symm,
    fun h ↦ h ▸ ⟨fun _ hp ↦ let ⟨h, e⟩ := (hSm _).mp hp; ⟨h, natZF_mem_omega h, e⟩,
      fun h _ ↦ (hSm _).mpr ⟨h, rfl⟩⟩⟩

/-- $\Delta_0$-predicate characterizing finite/full initial segments `F` of the formula-stage
sequence `h ↦ formStage h` on domain `D` relative to `w = ZFSet.omega`. -/
def IsFormSeq (w D F : ZFSet.{u}) : Prop :=
  (∀ p ∈ F, ∃ k A, p = pair k A ∧ k ∈ D) ∧ (∀ k ∈ D, ∃ u v, pair u v ∈ F ∧ u = k) ∧
  (∀ k A₁, pair k A₁ ∈ F → ∀ k' A₂, pair k' A₂ ∈ F → k = k' → A₁ = A₂) ∧
  (∀ k A, pair k A ∈ F → k = ∅ → IsFormZero w A) ∧
  (∀ k A, pair k A ∈ F → ∀ k' B, pair k' B ∈ F → k' = insert k k → IsFormStep A B)

/-- Definitional unfolding of `ZFSet.IsFormSeq`. -/
theorem isFormSeq_def (w D F : ZFSet.{u}) :
    IsFormSeq w D F = ((∀ p ∈ F, ∃ k A, p = pair k A ∧ k ∈ D) ∧
      (∀ k ∈ D, ∃ u v, pair u v ∈ F ∧ u = k) ∧
      (∀ k A₁, pair k A₁ ∈ F → ∀ k' A₂, pair k' A₂ ∈ F → k = k' → A₁ = A₂) ∧
      (∀ k A, pair k A ∈ F → k = ∅ → IsFormZero w A) ∧
      (∀ k A, pair k A ∈ F → ∀ k' B, pair k' B ∈ F → k' = insert k k → IsFormStep A B)) := by
  rfl

/-- `ZFSet.IsFormSeq` is $\Delta_0$-definable. -/
theorem isD0_isFormSeq :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ IsFormSeq (xs 0) (xs 1) (xs 2)) :=
  (IsD0.bdAll (n := 3) 2 <| IsD0.bdEx_eq_pair 0 (IsD0.of_mem 0 4)).and <|
  (IsD0.bdAll (n := 3) 1 <| IsD0.bdEx_pair_mem 3 (IsD0.of_eq 0 2)).and <|
  (IsD0.bdAll_pair_mem (n := 3) 2 <| IsD0.bdAll_pair_mem 4 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)).and <|
  (IsD0.bdAll_pair_mem (n := 3) 2 <|
    (isD0_eq_empty.relabel ![0]).imp (isD0_isFormZero.relabel ![2, 1])).and <|
  (IsD0.bdAll_pair_mem (n := 3) 2 <| IsD0.bdAll_pair_mem 4 <|
    (isD0_eq_insert.relabel ![0, 2, 2]).imp (isD0_isFormStep.relabel ![3, 1]))

private lemma isFormPrefix_iff {k : ℕ} {F : ZFSet.{u}} :
    IsFormSeq ZFSet.omega (natZF (k + 1)) F ↔ F = natSeqPrefix formStage k :=
  isNatSeq_eq_prefix_iff (fun _ ↦ isFormZero_iff) (fun _ _ ↦ isFormStep_iff)

/-- `IsFormSeq ZFSet.omega ZFSet.omega FS` holds if and only if `FS = formSeq`. -/
theorem isFormSeq_iff {FS : ZFSet.{u}} :
    IsFormSeq ZFSet.omega ZFSet.omega FS ↔ FS = formSeq :=
  isNatSeq_eq_full_iff (fun _ ↦ isFormZero_iff) (fun _ _ ↦ isFormStep_iff)
    (fun _ ↦ mem_formSeq_iff)

/-- $\Delta_0$-predicate asserting that `FA` is the union of all formula stages recorded in `FS`. -/
def IsFormAll (FS FA : ZFSet.{u}) : Prop :=
  (∀ c ∈ FA, ∃ p ∈ FS, ∃ n A, p = pair n A ∧ c ∈ A) ∧
  (∀ p ∈ FS, ∀ n A, p = pair n A → ∀ c ∈ A, c ∈ FA)

/-- Definitional unfolding of `ZFSet.IsFormAll`. -/
theorem isFormAll_def (FS FA : ZFSet.{u}) :
    IsFormAll FS FA = ((∀ c ∈ FA, ∃ p ∈ FS, ∃ n A, p = pair n A ∧ c ∈ A) ∧
      (∀ p ∈ FS, ∀ n A, p = pair n A → ∀ c ∈ A, c ∈ FA)) := by rfl

/-- `ZFSet.IsFormAll` is $\Delta_0$-definable. -/
theorem isD0_isFormAll : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsFormAll (xs 0) (xs 1)) :=
  (IsD0.bdAll (n := 2) 1 <| IsD0.bdEx 1 <| IsD0.bdEx_eq_pair 0 (IsD0.of_mem 3 1)).and
    (IsD0.bdAll (n := 2) 0 <| IsD0.bdAll_eq_pair 0 <| IsD0.bdAll 1 (IsD0.of_mem 0 5))

/-- `IsFormAll formSeq FA` holds if and only if `FA = formAll`. -/
theorem isFormAll_iff {FA : ZFSet.{u}} : IsFormAll formSeq FA ↔ FA = formAll := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ZFSet.ext fun c ↦ ?_,
    fun h ↦ h ▸ ⟨fun _ hc ↦ ?_, fun _ hp _ _ e _ hc ↦ ?_⟩⟩
  · rw [mem_formAll_iff]
    exact ⟨fun hc ↦ let ⟨_, hp, _, _, rfl, hcA⟩ := h1 c hc; let ⟨h, hp'⟩ := mem_formSeq_iff.mp hp
      ⟨h, (pair_injective hp').2 ▸ hcA⟩,
      fun ⟨h, hc⟩ ↦ h2 _ (mem_formSeq_iff.mpr ⟨h, rfl⟩) _ _ rfl c hc⟩
  · obtain ⟨h, hc⟩ := mem_formAll_iff.mp hc
    exact ⟨_, mem_formSeq_iff.mpr ⟨h, rfl⟩, _, _, rfl, hc⟩
  · obtain ⟨h, hp'⟩ := mem_formSeq_iff.mp hp
    exact mem_formAll_iff.mpr ⟨h, (pair_injective (e.symm.trans hp')).2 ▸ hc⟩

private def SatClauseRec (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (u w Q c s : ZFSet.{u}) : Prop :=
  (∃ t pl, c = pair t pl ∧ t = natZF 1 ∧ ∃ i j, pl = pair i j ∧ ∃ a ∈ u, pair i a ∈ s ∧
    pair j a ∈ s) ∨
  (∃ t pl, c = pair t pl ∧ t = natZF 2 ∧ ∃ i j, pl = pair i j ∧ ∃ a ∈ u, ∃ b ∈ u, pair i a ∈ s ∧
    pair j b ∈ s ∧ a ∈ b) ∨
  (∃ t pl, c = pair t pl ∧ t = natZF 3 ∧
    ∃ c₁ c₂, pl = pair c₁ c₂ ∧ (R u w Q c₁ s → R u w Q c₂ s)) ∨
  (∃ t c₁, c = pair t c₁ ∧ t = natZF 4 ∧
    ∀ n ∈ w, IsFinSeqW w n u s → ∀ a ∈ u, ∃ s' ∈ Q, IsExt s n a s' ∧ R u w Q c₁ s')

private lemma isD0_satClauseRec
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦ R (xs 0) (xs 1) (xs 2) (xs 3) (xs 4))) :
    IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦ SatClauseRec R (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) :=
  (IsD0.bdEx_eq_pair (n := 5) 3 <| ((isD0_eq_natZF 1).relabel ![0]).and <| IsD0.bdEx_eq_pair 1 <|
    IsD0.bdEx 4 <| (isD0_pair_mem.relabel ![1, 0, 9]).and
      (isD0_pair_mem.relabel ![2, 0, 9])).or <|
  (IsD0.bdEx_eq_pair (n := 5) 3 <| ((isD0_eq_natZF 2).relabel ![0]).and <| IsD0.bdEx_eq_pair 1 <|
    IsD0.bdEx 4 <| IsD0.bdEx 5 <|
      (isD0_pair_mem.relabel ![2, 1, 10]).and <|
        (isD0_pair_mem.relabel ![3, 0, 10]).and (IsD0.of_mem 1 0)).or <|
  (IsD0.bdEx_eq_pair (n := 5) 3 <| ((isD0_eq_natZF 3).relabel ![0]).and <| IsD0.bdEx_eq_pair 1 <|
    (hR.relabel ![4, 5, 6, 0, 8]).imp (hR.relabel ![4, 5, 6, 1, 8])).or <|
  (IsD0.bdEx_eq_pair (n := 5) 3 <| ((isD0_eq_natZF 4).relabel ![0]).and <| IsD0.bdAll 3 <|
    (isD0_isFinSeqW.relabel ![4, 0, 3, 7]).imp <| IsD0.bdAll 3 <| IsD0.bdEx 6 <|
    (isD0_isExt.relabel ![9, 2, 1, 0]).and (hR.relabel ![5, 6, 7, 4, 0]))

private def InSatStage : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
  | 0 => fun u w Q c s ↦
      InFormStage 0 w c ∧ s ∈ Q ∧ SatClauseRec (fun _ _ _ _ _ ↦ False) u w Q c s
  | h + 1 => fun u w Q c s ↦
      InFormStage (h + 1) w c ∧ s ∈ Q ∧ SatClauseRec (InSatStage h) u w Q c s

private lemma isD0_inSatStage (h : ℕ) :
    IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦ InSatStage h (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
  induction h with
  | zero =>
    exact (isD0_inFormStage 0 |>.relabel ![1, 3]).and
      ((IsD0.of_mem 4 2).and (isD0_satClauseRec (IsD0.bot (n := 5))))
  | succ h ih =>
    exact (isD0_inFormStage (h + 1) |>.relabel ![1, 3]).and
      ((IsD0.of_mem 4 2).and (isD0_satClauseRec ih))

private lemma satClauseRec_iff
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {u w Q Sh c s : ZFSet.{u}} (hR : ∀ c s, R u w Q c s ↔ pair c s ∈ Sh) :
    SatClauseRec R u w Q c s ↔ SatClause u w Q Sh c s := by
  refine or_congr Iff.rfl <| or_congr Iff.rfl <| or_congr ?_ ?_
  · refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_congr fun c₁ ↦ exists_congr fun c₂ ↦
      and_congr_right fun _ ↦ imp_congr (hR c₁ s) (hR c₂ s)
  · refine exists_congr fun _ ↦ exists_congr fun c₁ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr Iff.rfl <| forall₂_congr fun _ _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ hR c₁ _

private lemma inSatStage_iff (h : ℕ) (u c s : ZFSet.{u}) :
    InSatStage h u ZFSet.omega (finSeqs u) c s ↔ pair c s ∈ satStage u h := by
  induction h generalizing c s with
  | zero =>
    dsimp only [InSatStage]; rw [pair_mem_satStage_zero, inFormStage_iff 0 c]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      satClauseRec_iff fun _ _ ↦ (iff_false_intro (notMem_empty _)).symm
  | succ h ih =>
    dsimp only [InSatStage]; rw [pair_mem_satStage_succ, inFormStage_iff (h + 1) c]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ satClauseRec_iff ih

private lemma satStage_subset (u : ZFSet.{u}) (h : ℕ) :
    satStage u h ⊆ prod (formStage h) (finSeqs u) := by
  cases h with | zero => exact sep_subset | succ _ => exact sep_subset

/-- $\Delta_0$-predicate asserting that `S'` is the one-step Tarskian satisfaction relation over
structure `u`, formula stage `A`, and prior satisfaction relation `Sh`. -/
def IsSatStep (u w Q A Sh S' : ZFSet.{u}) : Prop :=
  (∀ p ∈ S', ∃ c s, p = pair c s ∧ c ∈ A ∧ s ∈ Q ∧ SatClause u w Q Sh c s) ∧
  (∀ c ∈ A, ∀ s ∈ Q, SatClause u w Q Sh c s → pair c s ∈ S')

/-- Definitional unfolding of `ZFSet.IsSatStep`. -/
theorem isSatStep_def (u w Q A Sh S' : ZFSet.{u}) :
    IsSatStep u w Q A Sh S' =
      ((∀ p ∈ S', ∃ c s, p = pair c s ∧ c ∈ A ∧ s ∈ Q ∧ SatClause u w Q Sh c s) ∧
       (∀ c ∈ A, ∀ s ∈ Q, SatClause u w Q Sh c s → pair c s ∈ S')) := by rfl

private lemma isD0_isSatStep :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsSatStep (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) :=
  (IsD0.bdAll (n := 6) 5 <| IsD0.bdEx_eq_pair 0 <| (IsD0.of_mem 0 6).and <|
    (IsD0.of_mem 1 5).and (isD0_satClause.relabel ![3, 4, 5, 7, 0, 1])).and
  (IsD0.bdAll (n := 6) 3 <| IsD0.bdAll (n := 7) 3 <|
    (isD0_satClause.relabel ![2, 3, 4, 6, 1, 0]).imp (isD0_pair_mem.relabel ![1, 0, 7]))

private lemma isSatStep_aux {u A Sh T S : ZFSet.{u}}
    (hT : ∀ c s, pair c s ∈ T ↔
      c ∈ A ∧ s ∈ finSeqs u ∧ SatClause u ZFSet.omega (finSeqs u) Sh c s)
    (hdom : ∀ p ∈ T, ∃ c ∈ A, ∃ s ∈ finSeqs u, p = pair c s) :
    IsSatStep u ZFSet.omega (finSeqs u) A Sh S ↔ S = T := by
  refine ⟨fun ⟨hsub, hinc⟩ ↦ ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩, ?_⟩
  · obtain ⟨c, s, rfl, hc, hs, hcl⟩ := hsub p hp; exact (hT c s).mpr ⟨hc, hs, hcl⟩
  · obtain ⟨c, hc, s, hs, rfl⟩ := hdom p hp; exact hinc c hc s hs ((hT c s).mp hp).2.2
  · rintro rfl; refine ⟨fun p hp ↦ ?_, fun c hc s hs hcl ↦ (hT c s).mpr ⟨hc, hs, hcl⟩⟩
    obtain ⟨c, hc, s, hs, rfl⟩ := hdom p hp; exact ⟨c, s, rfl, hc, hs, ((hT c s).mp hp).2.2⟩

private lemma isSatStep_zero_iff {u S : ZFSet.{u}} :
    IsSatStep u ZFSet.omega (finSeqs u) (formStage 0) ∅ S ↔ S = satStage u 0 :=
  isSatStep_aux (fun _ _ ↦ pair_mem_satStage_zero) fun _ hp ↦ mem_prod.mp (satStage_subset u 0 hp)

private lemma isSatStep_succ_iff {u S : ZFSet.{u}} {h : ℕ} :
    IsSatStep u ZFSet.omega (finSeqs u) (formStage (h + 1)) (satStage u h) S ↔
      S = satStage u (h + 1) :=
  isSatStep_aux (fun _ _ ↦ pair_mem_satStage_succ) fun _ hp ↦
    mem_prod.mp (satStage_subset u (h + 1) hp)

/-- $\Delta_0$-predicate asserting that `T` is a finite or full segment on `D` of the Tarskian
satisfaction table sequence over `u` along formula stages `FS`. -/
def IsSatSeq (u w Q FS e D T : ZFSet.{u}) : Prop :=
  e = ∅ ∧ (∀ p ∈ T, ∃ k S, p = pair k S ∧ k ∈ D) ∧
  (∀ k ∈ D, ∃ j S, pair j S ∈ T ∧ j = k) ∧
  (∀ k S₁, pair k S₁ ∈ T → ∀ k' S₂, pair k' S₂ ∈ T → k = k' → S₁ = S₂) ∧
  (∀ k S, pair k S ∈ T → k = e → ∀ k0 A, pair k0 A ∈ FS → k0 = e → IsSatStep u w Q A e S) ∧
  (∀ k S, pair k S ∈ T → ∀ k' S', pair k' S' ∈ T → k' = insert k k →
    ∀ kA A', pair kA A' ∈ FS → kA = k' → IsSatStep u w Q A' S S')

/-- Definitional unfolding of `ZFSet.IsSatSeq`. -/
theorem isSatSeq_def (u w Q FS e D T : ZFSet.{u}) :
    IsSatSeq u w Q FS e D T = (e = ∅ ∧ (∀ p ∈ T, ∃ k S, p = pair k S ∧ k ∈ D) ∧
      (∀ k ∈ D, ∃ j S, pair j S ∈ T ∧ j = k) ∧
      (∀ k S₁, pair k S₁ ∈ T → ∀ k' S₂, pair k' S₂ ∈ T → k = k' → S₁ = S₂) ∧
      (∀ k S, pair k S ∈ T → k = e → ∀ k0 A, pair k0 A ∈ FS → k0 = e → IsSatStep u w Q A e S) ∧
      (∀ k S, pair k S ∈ T → ∀ k' S', pair k' S' ∈ T → k' = insert k k →
        ∀ kA A', pair kA A' ∈ FS → kA = k' → IsSatStep u w Q A' S S')) := by rfl

private lemma isD0_isSatSeq :
    IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      IsSatSeq (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)) :=
  (isD0_eq_empty.relabel (n := 7) ![4]).and <|
  (IsD0.bdAll (n := 7) 6 <| IsD0.bdEx_eq_pair 0 (IsD0.of_mem 0 8)).and <|
  (IsD0.bdAll (n := 7) 5 <| IsD0.bdEx_pair_mem 7 (IsD0.of_eq 0 2)).and <|
  (IsD0.bdAll_pair_mem (n := 7) 6 <| IsD0.bdAll_pair_mem 8 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)).and <|
  (IsD0.bdAll_pair_mem (n := 7) 6 <| (IsD0.of_eq 0 6).imp <| IsD0.bdAll_pair_mem 5 <|
    (IsD0.of_eq 0 8).imp (isD0_isSatStep.relabel ![4, 5, 6, 1, 8, 3])).and
  (IsD0.bdAll_pair_mem (n := 7) 6 <| IsD0.bdAll_pair_mem 8 <|
    (isD0_eq_insert.relabel ![0, 2, 2]).imp <| IsD0.bdAll_pair_mem 7 <|
      (IsD0.of_eq 0 2).imp (isD0_isSatStep.relabel ![6, 7, 8, 1, 5, 3]))

private lemma isSatStep0_iff_aux {u S : ZFSet.{u}} :
    (∀ k0 A, pair k0 A ∈ formSeq → k0 = ∅ →
      IsSatStep u ZFSet.omega (finSeqs u) A ∅ S) ↔ S = satStage u 0 :=
  ⟨fun h0 ↦ isSatStep_zero_iff.mp (h0 _ _ (mem_formSeq_iff.mpr ⟨0, rfl⟩) natZF_zero),
    fun h _ _ hFS hk0 ↦ by
      obtain ⟨_, e⟩ := mem_formSeq_iff.mp hFS; obtain ⟨rfl, rfl⟩ := pair_injective e
      rw [natZF_injective (hk0.trans natZF_zero.symm)]; exact isSatStep_zero_iff.mpr h⟩

private lemma isSatStepS_iff_aux {u : ZFSet.{u}} {h : ℕ} {S' : ZFSet.{u}} :
    (∀ kA A', pair kA A' ∈ formSeq → kA = natZF (h + 1) →
      IsSatStep u ZFSet.omega (finSeqs u) A' (satStage u h) S') ↔ S' = satStage u (h + 1) :=
  ⟨fun hs ↦ isSatStep_succ_iff.mp (hs _ _ (mem_formSeq_iff.mpr ⟨h + 1, rfl⟩) rfl),
    fun h' _ _ hFS hkA ↦ by
      obtain ⟨_, e⟩ := mem_formSeq_iff.mp hFS; obtain ⟨rfl, rfl⟩ := pair_injective e
      rw [natZF_injective hkA]; exact isSatStep_succ_iff.mpr h'⟩

private lemma isSatPrefix_iff {u T : ZFSet.{u}} {k : ℕ} :
    IsSatSeq u ZFSet.omega (finSeqs u) formSeq ∅ (natZF (k + 1)) T ↔
      T = natSeqPrefix (satStage u) k :=
  (and_iff_right rfl).trans <|
    isNatSeq_eq_prefix_iff (fun _ ↦ isSatStep0_iff_aux) (fun _ _ ↦ isSatStepS_iff_aux)

private lemma isSatFull_iff {u T : ZFSet.{u}} :
    IsSatSeq u ZFSet.omega (finSeqs u) formSeq ∅ ZFSet.omega T ↔ T = satTable u :=
  (and_iff_right rfl).trans <| isNatSeq_eq_full_iff
    (fun _ ↦ isSatStep0_iff_aux) (fun _ _ ↦ isSatStepS_iff_aux) (fun _ ↦ mem_satTable_iff)

/-- $\Delta_0$-predicate asserting that `u` equals the definable powerset of `u₀` via coded finite
sequences `Q₀` and coded satisfaction table `T₀`. -/
def IsDefStep (w FA u₀ Q₀ T₀ u : ZFSet.{u}) : Prop :=
  (∀ y ∈ u, (∀ z ∈ y, z ∈ u₀) ∧
    ∃ c ∈ FA, ∃ s ∈ Q₀, ∀ z ∈ u₀, z ∈ y ↔
      ∀ n ∈ w, IsFinSeqW w n u₀ s →
        ∃ s' ∈ Q₀, IsExt s n z s' ∧ ∃ h S, pair h S ∈ T₀ ∧ pair c s' ∈ S) ∧
  (∀ c ∈ FA, ∀ s ∈ Q₀, ∃ y ∈ u, ∀ z ∈ u₀, z ∈ y ↔
    ∀ n ∈ w, IsFinSeqW w n u₀ s →
      ∃ s' ∈ Q₀, IsExt s n z s' ∧ ∃ h S, pair h S ∈ T₀ ∧ pair c s' ∈ S)

/-- Definitional unfolding of `ZFSet.IsDefStep`. -/
theorem isDefStep_def (w FA u₀ Q₀ T₀ u : ZFSet.{u}) :
    IsDefStep w FA u₀ Q₀ T₀ u = ((∀ y ∈ u, (∀ z ∈ y, z ∈ u₀) ∧
      ∃ c ∈ FA, ∃ s ∈ Q₀, ∀ z ∈ u₀, z ∈ y ↔
        ∀ n ∈ w, IsFinSeqW w n u₀ s →
          ∃ s' ∈ Q₀, IsExt s n z s' ∧ ∃ h S, pair h S ∈ T₀ ∧ pair c s' ∈ S) ∧
      (∀ c ∈ FA, ∀ s ∈ Q₀, ∃ y ∈ u, ∀ z ∈ u₀, z ∈ y ↔
        ∀ n ∈ w, IsFinSeqW w n u₀ s →
          ∃ s' ∈ Q₀, IsExt s n z s' ∧ ∃ h S, pair h S ∈ T₀ ∧ pair c s' ∈ S)) := by rfl

private lemma isD0_isDefStep :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsDefStep (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) :=
  have hM : IsD0 8 (fun xs : Fin 8 → ZFSet.{u} ↦
      ∀ z ∈ xs 2, z ∈ xs 7 ↔ ∀ n ∈ xs 0, IsFinSeqW (xs 0) n (xs 2) (xs 6) →
        ∃ s' ∈ xs 3, IsExt (xs 6) n z s' ∧ ∃ h S, pair h S ∈ xs 4 ∧ pair (xs 5) s' ∈ S) :=
    IsD0.bdAll (n := 8) 2 <| (IsD0.of_mem 0 8).iff <| IsD0.bdAll 1 <|
      (isD0_isFinSeqW.relabel ![2, 0, 4, 8]).imp <| IsD0.bdEx 5 <|
        (isD0_isExt.relabel ![9, 1, 2, 0]).and
          (IsD0.bdEx_pair_mem 7 (isD0_pair_mem.relabel ![10, 2, 1]))
  (IsD0.bdAll (n := 6) 5 <| (IsD0.bdAll 0 (IsD0.of_mem 0 4)).and <|
    IsD0.bdEx 2 <| IsD0.bdEx 5 (hM.relabel ![3, 4, 5, 6, 7, 1, 0, 2])).and
  (IsD0.bdAll (n := 6) 1 <| IsD0.bdAll (n := 7) 4 <|
    IsD0.bdEx 7 (hM.relabel ![3, 4, 5, 6, 7, 2, 1, 0]))

private lemma isDefStep_iff {u₀ u : ZFSet.{u}} :
    IsDefStep ZFSet.omega formAll u₀ (finSeqs u₀) (satTable u₀) u ↔
      u = definablePowerset u₀ := by
  have hSA (c s' : ZFSet.{u}) : (∃ h S, pair h S ∈ satTable u₀ ∧ pair c s' ∈ S) ↔
      pair c s' ∈ satAll u₀ := by
    rw [mem_satAll_iff]
    exact ⟨fun ⟨_, _, hp, hm⟩ ↦
        let ⟨k, e⟩ := mem_satTable_iff.mp hp; ⟨k, (pair_injective e).2 ▸ hm⟩,
      fun ⟨k, hm⟩ ↦ ⟨natZF k, satStage u₀ k, mem_satTable_iff.mpr ⟨k, rfl⟩, hm⟩⟩
  have hWit {m : ℕ} (xs : Fin m → u₀) (c z : ZFSet.{u}) :
      (∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u₀ (encodeTuple xs) →
        ∃ s' ∈ finSeqs u₀, IsExt (encodeTuple xs) n z s' ∧
          ∃ h S, pair h S ∈ satTable u₀ ∧ pair c s' ∈ S) ↔
      (∃ s' ∈ finSeqs u₀, IsExt (encodeTuple xs) (natZF m) z s' ∧ pair c s' ∈ satAll u₀) :=
    ⟨fun h ↦ let ⟨s', hs', hext, hm⟩ := h _ (natZF_mem_omega m) (isFinSeq_encodeTuple xs)
        ⟨s', hs', hext, (hSA c s').mp hm⟩,
      fun ⟨s', hs', hext, hm⟩ _ _ hfin ↦ isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs) ▸
        ⟨s', hs', hext, (hSA c s').mpr hm⟩⟩
  constructor
  · rintro ⟨hsub, hinc⟩; ext y; rw [mem_definablePowerset_iff_satAll]; constructor
    · intro hy; obtain ⟨hyu, c, hc, s, hs, hiff⟩ := hsub y hy
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      refine ⟨hyu, c, hc, encodeTuple xs, hs, fun n _ hfin z hz ↦ ?_⟩
      rw [hiff z hz, hWit xs c z, isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs)]
    · rintro ⟨hyu, c, hc, s, hs, hdef⟩; obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      obtain ⟨y', hy'u, hiff'⟩ := hinc c hc (encodeTuple xs) hs
      suffices hEq : y' = y from hEq ▸ hy'u
      ext z; by_cases hz : z ∈ u₀
      · rw [hiff' z hz, hWit xs c z]
        exact (hdef _ (natZF_mem_omega m) (isFinSeq_encodeTuple xs) z hz).symm
      · exact iff_of_false (fun h ↦ hz ((hsub y' hy'u).1 z h)) (fun h ↦ hz (hyu h))
  · rintro rfl; refine ⟨fun y hy ↦ ?_, fun c hc s hs ↦ ?_⟩
    · obtain ⟨hyu, c, hc, s, hs, hdef⟩ := mem_definablePowerset_iff_satAll.mp hy
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      refine ⟨hyu, c, hc, encodeTuple xs, hs, fun z hz ↦ ?_⟩
      rw [hWit xs c z]; exact hdef _ (natZF_mem_omega m) (isFinSeq_encodeTuple xs) z hz
    · obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      let y := u₀.sep (fun z ↦ ∃ s' ∈ finSeqs u₀,
        IsExt (encodeTuple xs) (natZF m) z s' ∧ pair c s' ∈ satAll u₀)
      refine ⟨y, mem_definablePowerset_iff_satAll.mpr ⟨fun _ hz ↦ (mem_sep.mp hz).1, c, hc,
        encodeTuple xs, hs, fun n _ hfin z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
      · rw [isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs)]
        simp only [y, mem_sep, hz, true_and]
      · rw [hWit xs c z]; simp only [y, mem_sep, hz, true_and]

/-! ### 4. Constructible Recursion Witness `lFullSeq` and Stage Bounds -/

/-- The finite-graph sequence up to ordinal `α` recording each stage `constructible ξ` together with
its finite-tuple collection `finSeqs (constructible ξ)` and satisfaction table
`satTable (constructible ξ)`. -/
noncomputable def lFullSeq (α : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ ξ : Set.Iic α, ({pair ξ.1.toZFSet (pair (constructible ξ.1)
    (pair (finSeqs (constructible ξ.1)) (satTable (constructible ξ.1))))} : ZFSet.{u})

/-- Definitional unfolding of `ZFSet.lFullSeq`. -/
theorem lFullSeq_def (α : Ordinal.{u}) :
    lFullSeq α = ⋃ ξ : Set.Iic α, ({pair ξ.1.toZFSet (pair (constructible ξ.1)
      (pair (finSeqs (constructible ξ.1)) (satTable (constructible ξ.1))))} : ZFSet.{u}) := by
  rfl

/-- Membership characterization for `ZFSet.lFullSeq`. -/
theorem mem_lFullSeq_iff {α : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ lFullSeq α ↔ ∃ ξ : Ordinal.{u}, ξ ≤ α ∧ p = pair ξ.toZFSet (pair (constructible ξ)
      (pair (finSeqs (constructible ξ)) (satTable (constructible ξ)))) := by
  simp only [lFullSeq, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ.1, ξ.2, h⟩, fun ⟨ξ, hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, h⟩⟩

/-- $\Delta_0$-predicate asserting that `F` is the transfinite constructible recursion graph
`lFullSeq α` up to ordinal `α`, relative to `ω = w`, `formSeq = FS`, `formAll = FA`, and `∅ = e`. -/
def IsLFullSeq (w FS FA e α F : ZFSet.{u}) : Prop :=
  e = ∅ ∧ α.IsOrdinal ∧
  (∀ p ∈ F, ∃ ξ v, p = pair ξ v ∧ (ξ ∈ α ∨ ξ = α)) ∧
  (∀ ξ ∈ insert α α, ∃ j v, pair j v ∈ F ∧ j = ξ) ∧
  (∀ ξ v₁, pair ξ v₁ ∈ F → ∀ ξ' v₂, pair ξ' v₂ ∈ F → ξ = ξ' → v₁ = v₂) ∧
  (∀ ξ v, pair ξ v ∈ F →
    ∃ u r, v = pair u r ∧ ∃ Q T, r = pair Q T ∧ IsFinSeqs u w Q ∧ IsSatSeq u w Q FS e w T) ∧
  (∀ ξ v, pair ξ v ∈ F → ξ = e → ∀ u r, v = pair u r → u = e) ∧
  (∀ ξ v, pair ξ v ∈ F → ∀ η ∈ ξ, ξ = insert η η → ∀ u r, v = pair u r →
    ∀ η' v₀, pair η' v₀ ∈ F → η' = η → ∀ u₀ r₀, v₀ = pair u₀ r₀ →
      ∀ Q₀ T₀, r₀ = pair Q₀ T₀ → IsDefStep w FA u₀ Q₀ T₀ u) ∧
  (∀ ξ v, pair ξ v ∈ F → ξ ≠ e → (¬ ∃ η ∈ ξ, ξ = insert η η) → ∀ u r, v = pair u r →
    (∀ z ∈ u, ∃ η ∈ ξ, ∃ η' v', pair η' v' ∈ F ∧ η' = η ∧ ∃ u' r', v' = pair u' r' ∧ z ∈ u') ∧
    (∀ η ∈ ξ, ∀ η' v', pair η' v' ∈ F → η' = η → ∀ u' r', v' = pair u' r' → ∀ z ∈ u', z ∈ u))

/-- Definitional unfolding of `ZFSet.IsLFullSeq`. -/
theorem isLFullSeq_def (w FS FA e α F : ZFSet.{u}) :
    IsLFullSeq w FS FA e α F = (e = ∅ ∧ α.IsOrdinal ∧
      (∀ p ∈ F, ∃ ξ v, p = pair ξ v ∧ (ξ ∈ α ∨ ξ = α)) ∧
      (∀ ξ ∈ insert α α, ∃ j v, pair j v ∈ F ∧ j = ξ) ∧
      (∀ ξ v₁, pair ξ v₁ ∈ F → ∀ ξ' v₂, pair ξ' v₂ ∈ F → ξ = ξ' → v₁ = v₂) ∧
      (∀ ξ v, pair ξ v ∈ F → ∃ u r, v = pair u r ∧ ∃ Q T, r = pair Q T ∧
        IsFinSeqs u w Q ∧ IsSatSeq u w Q FS e w T) ∧
      (∀ ξ v, pair ξ v ∈ F → ξ = e → ∀ u r, v = pair u r → u = e) ∧
      (∀ ξ v, pair ξ v ∈ F → ∀ η ∈ ξ, ξ = insert η η → ∀ u r, v = pair u r →
        ∀ η' v₀, pair η' v₀ ∈ F → η' = η → ∀ u₀ r₀, v₀ = pair u₀ r₀ →
          ∀ Q₀ T₀, r₀ = pair Q₀ T₀ → IsDefStep w FA u₀ Q₀ T₀ u) ∧
      (∀ ξ v, pair ξ v ∈ F → ξ ≠ e → (¬ ∃ η ∈ ξ, ξ = insert η η) → ∀ u r, v = pair u r →
        (∀ z ∈ u, ∃ η ∈ ξ, ∃ η' v', pair η' v' ∈ F ∧ η' = η ∧
          ∃ u' r', v' = pair u' r' ∧ z ∈ u') ∧
        (∀ η ∈ ξ, ∀ η' v', pair η' v' ∈ F → η' = η →
          ∀ u' r', v' = pair u' r' → ∀ z ∈ u', z ∈ u))) := by rfl

/-- `ZFSet.IsLFullSeq` is $\Delta_0$-definable. -/
theorem isD0_isLFullSeq :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsLFullSeq (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) :=
  (isD0_eq_empty.relabel (n := 6) ![3]).and <| (isD0_isOrdinal.relabel (n := 6) ![4]).and <|
  (IsD0.bdAll (n := 6) 5 <| IsD0.bdEx_eq_pair 0 <| (IsD0.of_mem 0 7).or (IsD0.of_eq 0 7)).and <|
  (IsD0.bdAll_insert_self (n := 6) 4 <| IsD0.bdEx_pair_mem 6 (IsD0.of_eq 0 2)).and <|
  (IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdAll_pair_mem 7 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)).and <|
  (IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdEx_eq_pair 1 <| IsD0.bdEx_eq_pair 1 <|
    (isD0_isFinSeqs.relabel ![2, 6, 0]).and (isD0_isSatSeq.relabel ![2, 6, 0, 7, 9, 6, 1])).and <|
  (IsD0.bdAll_pair_mem (n := 6) 5 <| (IsD0.of_eq 0 5).imp <|
    IsD0.bdAll_eq_pair 1 (IsD0.of_eq 0 7)).and <|
  (IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdAll 0 <|
    (isD0_eq_insert.relabel ![1, 0, 0]).imp <| IsD0.bdAll_eq_pair 2 <|
      IsD0.bdAll_pair_mem 10 <| (IsD0.of_eq 0 4).imp <| IsD0.bdAll_eq_pair 1 <|
        IsD0.bdAll_eq_pair 1 <| isD0_isDefStep.relabel ![11, 13, 2, 0, 1, 6]).and
  (IsD0.bdAll_pair_mem (n := 6) 5 <| (IsD0.of_eq 0 5).not.imp <|
    (IsD0.bdEx 0 (isD0_eq_insert.relabel ![1, 0, 0])).not.imp <| IsD0.bdAll_eq_pair 1 <|
      (IsD0.bdAll 0 <| IsD0.bdEx 3 <| IsD0.bdEx_pair_mem 11 <|
        (IsD0.of_eq 0 2).and <| IsD0.bdEx_eq_pair 1 (IsD0.of_mem 5 0)).and
      (IsD0.bdAll 2 <| IsD0.bdAll_pair_mem 10 <| (IsD0.of_eq 0 2).imp <|
        IsD0.bdAll_eq_pair 1 <| IsD0.bdAll 0 (IsD0.of_mem 0 6)))

/-- Uniqueness characterization of `ZFSet.IsLFullSeq` against `ZFSet.lFullSeq`. -/
theorem isLFullSeq_iff {α F : ZFSet.{u}} :
    IsLFullSeq ZFSet.omega formSeq formAll ∅ α F ↔
      ∃ o : Ordinal.{u}, α = o.toZFSet ∧ F = lFullSeq o := by
  have hins : ∀ {ξ o : Ordinal.{u}}, ξ ≤ o → ξ.toZFSet ∈ insert o.toZFSet o.toZFSet := fun h ↦ by
    rw [← toZFSet_add_one_eq_insert, Ordinal.toZFSet_mem_toZFSet_iff]; exact Order.lt_succ_of_le h
  constructor
  · rintro ⟨_, hord, hdom, htot, hfun, hqt, hzero, hsucc, hlim⟩
    obtain ⟨o, rfl⟩ := isOrdinal_exists_toZFSet hord; refine ⟨o, rfl, ?_⟩
    have hval : ∀ ξ ≤ o, pair ξ.toZFSet (pair (constructible ξ)
        (pair (finSeqs (constructible ξ)) (satTable (constructible ξ)))) ∈ F := fun ξ ↦ by
      induction ξ using Ordinal.limitRecOn with
      | zero =>
        intro _; obtain ⟨_, v, hp, rfl⟩ := htot _ (hins zero_le)
        obtain ⟨u, r, rfl, Q, T, rfl, hQ, hT⟩ := hqt _ _ hp
        obtain rfl : u = ∅ := hzero _ _ hp Ordinal.toZFSet_zero _ _ rfl
        obtain rfl := isFinSeqs_iff.mp hQ; rw [isSatFull_iff.mp hT] at hp
        simpa only [constructible_zero] using hp
      | add_one η ih =>
        intro hle; obtain ⟨_, v, hp, rfl⟩ := htot _ (hins hle)
        obtain ⟨u, r, rfl, Q, T, rfl, hQ, hT⟩ := hqt _ _ hp
        have hu : u = constructible (η + 1) := constructible_add_one η ▸ isDefStep_iff.mp
          (hsucc _ _ hp _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ η))
            (toZFSet_add_one_eq_insert η) _ _ rfl _ _ (ih ((Order.le_succ η).trans hle))
            rfl _ _ rfl _ _ rfl)
        subst hu; obtain rfl := isFinSeqs_iff.mp hQ; rw [isSatFull_iff.mp hT] at hp; exact hp
      | limit l hl ih =>
        intro hle; obtain ⟨_, v, hp, rfl⟩ := htot _ (hins hle)
        obtain ⟨u, r, rfl, Q, T, rfl, hQ, hT⟩ := hqt _ _ hp
        have hlne : l.toZFSet ≠ ∅ :=
          fun h ↦ hl.ne_bot (Ordinal.toZFSet_injective (h.trans Ordinal.toZFSet_zero.symm))
        have hlns : ¬ ∃ η ∈ l.toZFSet, l.toZFSet = insert η η := by
          rintro ⟨η, hη, heq⟩; obtain ⟨ζ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
          exact Order.not_isSuccLimit_succ ζ (Order.succ_eq_add_one ζ ▸
            Ordinal.toZFSet_injective (heq.trans (toZFSet_add_one_eq_insert ζ).symm) ▸ hl)
        obtain ⟨hsub, hsup⟩ := hlim _ _ hp hlne hlns _ _ rfl
        have hu : u = constructible l := by
          rw [constructible_of_isSuccLimit hl]; ext z; rw [mem_iUnion]; constructor
          · intro hz; obtain ⟨η, hηl, η', v', hp', eη, u', r', hv', hzu'⟩ := hsub z hz
            obtain ⟨ζ, hζl, hηζ⟩ := Ordinal.mem_toZFSet_iff.mp hηl
            have hv'eq := hfun _ _ hp' _ _ (ih ζ hζl (hζl.le.trans hle)) (eη.trans hηζ.symm)
            exact ⟨⟨ζ, hζl⟩, (pair_injective (hv'.symm.trans hv'eq)).1 ▸ hzu'⟩
          · rintro ⟨⟨ζ, hζl⟩, hz⟩
            exact hsup ζ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζl) _ _
              (ih ζ hζl (hζl.le.trans hle)) rfl _ _ rfl z hz
        subst hu; obtain rfl := isFinSeqs_iff.mp hQ; rw [isSatFull_iff.mp hT] at hp; exact hp
    ext p; rw [mem_lFullSeq_iff]; refine ⟨fun hp ↦ ?_, fun ⟨ξ, hle, e⟩ ↦ e ▸ hval ξ hle⟩
    obtain ⟨j, v, rfl, hj⟩ := hdom p hp
    have hj' : j ∈ insert o.toZFSet o.toZFSet := mem_insert_iff.mpr hj.symm
    rw [← toZFSet_add_one_eq_insert] at hj'; obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj'
    exact ⟨ξ, Order.le_of_lt_succ hξ,
      congrArg (pair ξ.toZFSet) (hfun _ v hp _ _ (hval ξ (Order.le_of_lt_succ hξ)) rfl)⟩
  · rintro ⟨o, rfl, rfl⟩; refine ⟨rfl, isOrdinal_toZFSet o, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨ξ, hξ, rfl⟩ := mem_lFullSeq_iff.mp hp
      exact ⟨ξ.toZFSet, _, rfl, (mem_insert_iff.mp (hins hξ)).symm⟩
    · intro j hj; rw [← toZFSet_add_one_eq_insert] at hj
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      exact ⟨ξ.toZFSet, _, mem_lFullSeq_iff.mpr ⟨ξ, Order.le_of_lt_succ hξ, rfl⟩, rfl⟩
    · intro j₁ v₁ hp₁ j₂ v₂ hp₂ heq
      obtain ⟨ξ₁, _, h1⟩ := mem_lFullSeq_iff.mp hp₁; obtain ⟨ξ₂, _, h2⟩ := mem_lFullSeq_iff.mp hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1; obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [Ordinal.toZFSet_injective heq]
    · intro j v hp
      obtain ⟨ξ, _, h1⟩ := mem_lFullSeq_iff.mp hp; obtain ⟨rfl, rfl⟩ := pair_injective h1
      exact ⟨constructible _, _, rfl, finSeqs (constructible _), satTable (constructible _), rfl,
        isFinSeqs_iff.mpr rfl, isSatFull_iff.mpr rfl⟩
    · intro j v hp hj u r hv; obtain ⟨ξ, _, h1⟩ := mem_lFullSeq_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1; obtain ⟨rfl, _⟩ := pair_injective hv
      obtain rfl : ξ = 0 := Ordinal.toZFSet_injective (hj.trans Ordinal.toZFSet_zero.symm)
      exact constructible_zero
    · intro j v hp η _ hjeq u r hv η' v₀ hp₀ hη' u₀ r₀ hv₀ Q₀ T₀ hr₀
      obtain ⟨ξ, _, h1⟩ := mem_lFullSeq_iff.mp hp; obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨ζ, _, h2⟩ := mem_lFullSeq_iff.mp hp₀; obtain ⟨rfl, rfl⟩ := pair_injective h2
      obtain ⟨rfl, _⟩ := pair_injective hv; obtain ⟨rfl, rfl⟩ := pair_injective hv₀
      obtain ⟨rfl, rfl⟩ := pair_injective hr₀; subst hη'
      obtain rfl : ξ = ζ + 1 :=
        Ordinal.toZFSet_injective (hjeq.trans (toZFSet_add_one_eq_insert ζ).symm)
      exact isDefStep_iff.mpr (constructible_add_one ζ)
    · intro j v hp hjne hjns u r hv; obtain ⟨ξ, hξo, h1⟩ := mem_lFullSeq_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1; obtain ⟨rfl, _⟩ := pair_injective hv
      have hlim : IsSuccLimit ξ := Ordinal.isSuccLimit_iff.mpr
        ⟨fun h ↦ hjne (h ▸ Ordinal.toZFSet_zero), Order.isSuccPrelimit_iff_succ_lt.mpr fun ζ hζ ↦
          (lt_or_eq_of_le (Order.succ_le_of_lt hζ)).elim id fun heq ↦ (hjns ⟨ζ.toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ, heq ▸ toZFSet_add_one_eq_insert ζ⟩).elim⟩
      rw [constructible_of_isSuccLimit hlim]; constructor
      · intro z hz; obtain ⟨⟨ζ, hζξ⟩, hzζ⟩ := mem_iUnion.mp hz
        exact ⟨ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζξ, ζ.toZFSet, _,
          mem_lFullSeq_iff.mpr ⟨ζ, hζξ.le.trans hξo, rfl⟩, rfl, constructible ζ, _, rfl, hzζ⟩
      · intro η hη η' v' hp' hη' u' r' hv' z hz
        obtain ⟨ζ, hζξ, hηζ⟩ := Ordinal.mem_toZFSet_iff.mp hη
        obtain ⟨ζ', _, h2⟩ := mem_lFullSeq_iff.mp hp'; obtain ⟨e1, e2⟩ := pair_injective h2
        obtain rfl : ζ' = ζ := Ordinal.toZFSet_injective (e1.symm.trans (hη'.trans hηζ.symm))
        exact mem_iUnion.mpr ⟨⟨ζ', hζξ⟩, (pair_injective (hv'.symm.trans e2)).1 ▸ hz⟩

/-- $\Delta_0$-predicate asserting that `F = lFullSeq o`, `ν = o.toZFSet`, and `x ∈ L_o`. -/
def InLStage (w FS FA e x ν F : ZFSet.{u}) : Prop :=
  IsLFullSeq w FS FA e ν F ∧ ∃ u v, pair u v ∈ F ∧ u = ν ∧ ∃ s r, v = pair s r ∧ x ∈ s

/-- Definitional unfolding of `ZFSet.InLStage`. -/
theorem inLStage_def (w FS FA e x ν F : ZFSet.{u}) :
    InLStage w FS FA e x ν F = (IsLFullSeq w FS FA e ν F ∧
      ∃ u v, pair u v ∈ F ∧ u = ν ∧ ∃ s r, v = pair s r ∧ x ∈ s) := by rfl

/-- `ZFSet.InLStage` is $\Delta_0$-definable. -/
theorem isD0_inLStage :
    IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      InLStage (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)) :=
  (isD0_isLFullSeq.relabel (n := 7) ![0, 1, 2, 3, 5, 6]).and
    (IsD0.bdEx_pair_mem (n := 7) 6 <|
      (IsD0.of_eq 0 7).and <| IsD0.bdEx_eq_pair 1 (IsD0.of_mem 8 0))

/-- Characterization of `ZFSet.InLStage` in terms of `constructible o` and `lFullSeq o`. -/
theorem inLStage_iff {x ν F : ZFSet.{u}} :
    InLStage ZFSet.omega formSeq formAll ∅ x ν F ↔
      ∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = lFullSeq o ∧ x ∈ constructible o := by
  constructor
  · rintro ⟨hL, _, _, hp, rfl, _, _, rfl, hxs⟩
    obtain ⟨o, rfl, rfl⟩ := isLFullSeq_iff.mp hL; obtain ⟨_, _, hpeq⟩ := mem_lFullSeq_iff.mp hp
    obtain ⟨hu, hv⟩ := pair_injective hpeq; obtain rfl := Ordinal.toZFSet_injective hu
    obtain ⟨rfl, _⟩ := pair_injective hv; exact ⟨o, rfl, rfl, hxs⟩
  · rintro ⟨o, rfl, rfl, hxo⟩; exact ⟨isLFullSeq_iff.mpr ⟨o, rfl, rfl⟩, o.toZFSet, _,
      mem_lFullSeq_iff.mpr ⟨o, le_rfl, rfl⟩, rfl, constructible o, _, rfl, hxo⟩

private lemma pair_mem_constructible_omega0 {x y : ZFSet.{u}}
    (hx : x ∈ constructible (Ordinal.omega0 : Ordinal.{u}))
    (hy : y ∈ constructible (Ordinal.omega0 : Ordinal.{u})) :
    pair x y ∈ constructible (Ordinal.omega0 : Ordinal.{u}) := by
  rw [constructible_of_isSuccLimit Ordinal.isSuccLimit_omega0, mem_iUnion] at hx hy ⊢
  obtain ⟨⟨α, hα⟩, hxα⟩ := hx; obtain ⟨⟨β, hβ⟩, hyβ⟩ := hy
  exact ⟨⟨max α β + 1 + 1, Ordinal.isSuccLimit_omega0.add_one_lt
      (Ordinal.isSuccLimit_omega0.add_one_lt (max_lt hα hβ))⟩,
    pair_mem_constructible_add_two (constructible_subset_of_le (le_max_left α β) hxα)
      (constructible_subset_of_le (le_max_right α β) hyβ)⟩

private lemma formStage_subset_constructible_omega0 (h : ℕ) :
    formStage.{u} h ⊆ constructible (Ordinal.omega0 : Ordinal.{u}) := by
  have h0 : (∅ : ZFSet.{u}) ∈ constructible (Ordinal.omega0 : Ordinal.{u}) :=
    empty_mem_constructible_iff.mpr Ordinal.omega0_pos
  have hnat : ∀ n : ℕ, natZF.{u} n ∈ constructible (Ordinal.omega0 : Ordinal.{u}) :=
    fun n ↦ natZF_mem_constructible le_rfl n
  have hpair : ∀ {i j : ZFSet.{u}}, i ∈ ZFSet.omega → j ∈ ZFSet.omega →
      pair i j ∈ constructible (Ordinal.omega0 : Ordinal.{u}) := fun hi hj ↦ by
    obtain ⟨ii, rfl⟩ := mem_omega_iff_natZF.mp hi; obtain ⟨jj, rfl⟩ := mem_omega_iff_natZF.mp hj
    exact pair_mem_constructible_omega0 (hnat ii) (hnat jj)
  induction h with
  | zero =>
    intro c hc; rcases mem_formStage_zero_iff.mp hc with rfl | ⟨i, hi, j, hj, rfl | rfl⟩
    · exact pair_mem_constructible_omega0 (hnat 0) h0
    · exact pair_mem_constructible_omega0 (hnat 1) (hpair hi hj)
    · exact pair_mem_constructible_omega0 (hnat 2) (hpair hi hj)
  | succ h ih =>
    intro c hc
    rcases mem_formStage_succ_iff.mp hc with hA | ⟨c₁, h1, c₂, h2, rfl⟩ | ⟨c₁, h1, rfl⟩
    · exact ih hA
    · exact pair_mem_constructible_omega0 (hnat 3) (pair_mem_constructible_omega0 (ih h1) (ih h2))
    · exact pair_mem_constructible_omega0 (hnat 4) (ih h1)

private lemma omega_mem_cAdd {α : Ordinal.{u}} (h : Ordinal.omega0 ≤ α) {k : ℕ} (hk : 0 < k) :
    ZFSet.omega ∈ constructible (α + (k : Ordinal.{u})) :=
  omega_mem_constructible_iff.mpr (h.trans_lt (lt_add_nat α hk))

private lemma c_mem_cAdd {α ξ : Ordinal.{u}} (h : ξ ≤ α) {k : ℕ} (hk : 0 < k) :
    constructible ξ ∈ constructible (α + (k : Ordinal.{u})) :=
  constructible_mem_constructible_iff.mpr (h.trans_lt (lt_add_nat α hk))

private lemma formStage_mem_constructible_omega0_add_two (h : ℕ) :
    formStage.{u} h ∈ constructible (Ordinal.omega0 + (2 : ℕ)) := by
  have hEq : formStage.{u} h =
      (constructible (Ordinal.omega0 + (1 : ℕ))).sep (fun c ↦ InFormStage h ZFSet.omega c) := by
    ext c; rw [mem_sep, inFormStage_iff]
    exact ⟨fun hc ↦ ⟨constructible_subset_of_le le_self_add
      (formStage_subset_constructible_omega0 h hc), hc⟩, fun hc ↦ hc.2⟩
  exact hEq ▸ sep_mem_constructible_add_nat (α := Ordinal.omega0) (k := 1)
    ((isD0_inFormStage h).relabel ![1, 0]) ![⟨ZFSet.omega, omega_mem_cAdd le_rfl (by decide)⟩]

private lemma seq_mem_constructible_add_nat {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {k₀ : ℕ} {f : ℕ → ZFSet.{u}} {S : ZFSet.{u}}
    (hf : ∀ h : ℕ, f h ∈ constructible (α + (k₀ : Ordinal.{u})))
    (hS : ∀ p : ZFSet.{u}, p ∈ S ↔ ∃ h : ℕ, p = pair (natZF h) (f h))
    {Q : ZFSet.{u} → ZFSet.{u} → Prop} (hQ0 : ∀ F p, Q ∅ F → p ∈ F → False)
    (hQS : ∀ k F, Q (natZF (k + 1)) F ↔ F = natSeqPrefix f k)
    (hsep : (constructible (α + ((k₀ + 4 : ℕ) : Ordinal.{u}))).sep
      (fun p ↦ ∃ F ∈ constructible (α + ((k₀ + 3 : ℕ) : Ordinal.{u})),
        ∃ D ∈ ZFSet.omega, Q D F ∧ p ∈ F) ∈
      constructible (α + ((k₀ + 5 : ℕ) : Ordinal.{u}))) :
    S ∈ constructible (α + ((k₀ + 5 : ℕ) : Ordinal.{u})) := by
  suffices hEq : S = (constructible (α + ((k₀ + 4 : ℕ) : Ordinal.{u}))).sep (fun p ↦
      ∃ F ∈ constructible (α + ((k₀ + 3 : ℕ) : Ordinal.{u})),
        ∃ D ∈ ZFSet.omega, Q D F ∧ p ∈ F) from hEq ▸ hsep
  ext p; rw [mem_sep, hS p]; constructor
  · rintro ⟨h, rfl⟩
    exact ⟨constructible_subset_of_le (add_nat_le α (by omega : k₀ + 2 ≤ k₀ + 4))
        (pair_mem_constructible_add_nat (constructible_subset_of_le le_self_add
          (natZF_mem_constructible hα h)) (hf h)), natSeqPrefix f h,
      finPairUnion_mem_constructible_add_nat hα (k₀ := k₀) (n := h + 1) (fun j ↦ hf j.1),
      natZF (h + 1), natZF_mem_omega _, (hQS h _).mpr rfl,
      mem_natSeqPrefix_iff.mpr ⟨h, le_rfl, rfl⟩⟩
  · rintro ⟨_, F, _, D, hD, hQ, hpF⟩; obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hD
    rcases k with _ | k
    · exact (hQ0 F p (natZF_zero ▸ hQ) hpF).elim
    · rw [hQS] at hQ; subst hQ
      obtain ⟨h, _, rfl⟩ := mem_natSeqPrefix_iff.mp hpF; exact ⟨h, rfl⟩

/-- The full coded formula-stage sequence `formSeq` belongs to `constructible (ω + 7)`. -/
theorem formSeq_mem_constructible_omega0_add_seven :
    formSeq.{u} ∈ constructible (Ordinal.omega0 + (7 : ℕ)) :=
  seq_mem_constructible_add_nat le_rfl (k₀ := 2) formStage_mem_constructible_omega0_add_two
    (fun _ ↦ mem_formSeq_iff)
    (fun _ _ hF hpF ↦ let ⟨_, _, _, hk⟩ := hF.1 _ hpF; notMem_empty _ hk)
    (fun _ _ ↦ isFormPrefix_iff) <|
    sep_mem_constructible_add_nat (α := Ordinal.omega0) (k := 6)
      (IsD0.bdEx 1 <| IsD0.bdEx 3 <| (isD0_isFormSeq.relabel ![4, 0, 1]).and (IsD0.of_mem 2 1))
      ![⟨constructible (Ordinal.omega0 + (5 : ℕ)),
          constructible_mem_constructible_iff.mpr (add_nat_lt _ (by decide : 5 < 6))⟩,
        ⟨ZFSet.omega, omega_mem_cAdd le_rfl (by decide)⟩]

/-- The set `formAll` of all coded first-order formulas belongs to `constructible (ω + 8)`. -/
theorem formAll_mem_constructible_omega0_add_eight :
    formAll.{u} ∈ constructible (Ordinal.omega0 + (8 : ℕ)) := by
  have hEq : formAll.{u} = (constructible (Ordinal.omega0 + (7 : ℕ))).sep
      (fun c ↦ ∃ p ∈ formSeq, ∃ n A, p = pair n A ∧ c ∈ A) := ZFSet.ext fun c ↦ by
    rw [mem_sep, mem_formAll_iff]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨constructible_subset_of_le le_self_add
        (formStage_subset_constructible_omega0 h hc), pair (natZF h) (formStage h),
        mem_formSeq_iff.mpr ⟨h, rfl⟩, natZF h, formStage h, rfl, hc⟩,
      fun ⟨_, _, hp, _, _, heq, hcA⟩ ↦ let ⟨h, h2⟩ := mem_formSeq_iff.mp hp
        ⟨h, (pair_injective (heq.symm.trans h2)).2 ▸ hcA⟩⟩
  exact hEq ▸ sep_mem_constructible_add_nat (α := Ordinal.omega0) (k := 7)
    (IsD0.bdEx 1 <| IsD0.bdEx_eq_pair 0 (IsD0.of_mem 3 1))
    ![⟨formSeq, formSeq_mem_constructible_omega0_add_seven⟩]

private lemma encodeTuple_mem_constructible_add_three (ξ : Ordinal.{u})
    {m : ℕ} (xs : Fin m → constructible ξ) :
    encodeTuple xs ∈ constructible (max Ordinal.omega0 ξ + (3 : ℕ)) := by
  have hEq : encodeTuple xs = ⋃ i : Fin m, ({pair (natZF i.1) (xs i).1} : ZFSet.{u}) := by
    ext p; simp [mem_encodeTuple_iff]
  exact hEq ▸ finPairUnion_mem_constructible_add_nat (le_max_left Ordinal.omega0 ξ) (k₀ := 0)
    fun i ↦ by simpa using constructible_subset_of_le (le_max_right _ _) (xs i).2

/-- `finSeqs (constructible ξ)` belongs to `constructible (max ω ξ + 4)`. -/
theorem finSeqs_mem_constructible_add_four (ξ : Ordinal.{u}) :
    finSeqs (constructible ξ) ∈ constructible (max Ordinal.omega0 ξ + (4 : ℕ)) := by
  let μ := max Ordinal.omega0 ξ
  have hEq : finSeqs (constructible ξ) = (constructible (μ + (3 : ℕ))).sep
      (fun s ↦ ∃ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n (constructible ξ) s) := by
    ext s; rw [mem_sep, mem_finSeqs_iff]
    exact ⟨fun ⟨m, xs, hs⟩ ↦ hs ▸ ⟨encodeTuple_mem_constructible_add_three ξ xs, natZF m,
        natZF_mem_omega m, isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs)⟩,
      fun ⟨_, _, _, hfin⟩ ↦ let ⟨m, _, xs, h⟩ := isFinSeq_iff.mp (isFinSeqW_omega_iff.mp hfin)
        ⟨m, xs, h⟩⟩
  exact hEq ▸ sep_mem_constructible_add_nat (α := μ) (k := 3)
    (IsD0.bdEx 1 (isD0_isFinSeqW.relabel ![2, 0, 3, 1]))
    ![⟨ZFSet.omega, omega_mem_cAdd (le_max_left _ _) (by decide)⟩,
      ⟨constructible ξ, c_mem_cAdd (le_max_right _ _) (by decide)⟩]

private lemma satStage_mem_constructible_add_six (ξ : Ordinal.{u}) (h : ℕ) :
    satStage (constructible ξ) h ∈ constructible (max Ordinal.omega0 ξ + (6 : ℕ)) := by
  let μ := max Ordinal.omega0 ξ
  have hEq : satStage (constructible ξ) h = (constructible (μ + (5 : ℕ))).sep
      (fun p ↦ ∃ c s, p = pair c s ∧
        InSatStage h (constructible ξ) ZFSet.omega (finSeqs (constructible ξ)) c s) := by
    ext p; rw [mem_sep]
    refine ⟨fun hp ↦ ?_, fun ⟨_, c, s, hp, hs⟩ ↦ hp ▸ (inSatStage_iff h _ _ _).mp hs⟩
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp (satStage_subset _ h hp)
    obtain ⟨m, xs, hxs⟩ := mem_finSeqs_iff.mp hs
    exact ⟨hxs ▸ pair_mem_constructible_add_nat (constructible_subset_of_le
        ((le_max_left _ _).trans le_self_add) (formStage_subset_constructible_omega0 h hc))
        (encodeTuple_mem_constructible_add_three ξ xs),
      c, s, rfl, (inSatStage_iff h _ _ _).mpr hp⟩
  exact hEq ▸ sep_mem_constructible_add_nat (α := μ) (k := 5)
    (IsD0.bdEx_eq_pair 0 ((isD0_inSatStage h).relabel ![3, 4, 5, 0, 1]))
    ![⟨constructible ξ, c_mem_cAdd (le_max_right _ _) (by decide)⟩,
      ⟨ZFSet.omega, omega_mem_cAdd (le_max_left _ _) (by decide)⟩,
      ⟨finSeqs (constructible ξ), constructible_subset_of_le (add_nat_le μ (by decide : 4 ≤ 5))
        (finSeqs_mem_constructible_add_four ξ)⟩]

/-- `satTable (constructible ξ)` belongs to `constructible (max ω ξ + 11)`. -/
theorem satTable_mem_constructible_add_eleven (ξ : Ordinal.{u}) :
    satTable (constructible ξ) ∈ constructible (max Ordinal.omega0 ξ + (11 : ℕ)) :=
  let μ := max Ordinal.omega0 ξ
  seq_mem_constructible_add_nat (le_max_left Ordinal.omega0 ξ) (k₀ := 6)
    (satStage_mem_constructible_add_six ξ) (fun _ ↦ mem_satTable_iff)
    (fun _ _ hF hpF ↦ let ⟨_, _, _, hk⟩ := hF.2.1 _ hpF; notMem_empty _ hk)
    (fun _ _ ↦ isSatPrefix_iff) <|
    sep_mem_constructible_add_nat (α := μ) (k := 10)
      (IsD0.bdEx 1 <| IsD0.bdEx 4 <|
        (isD0_isSatSeq.relabel ![4, 5, 6, 7, 8, 0, 1]).and (IsD0.of_mem 2 1))
      ![⟨constructible (μ + (9 : ℕ)),
          constructible_mem_constructible_iff.mpr (add_nat_lt μ (by decide : 9 < 10))⟩,
        ⟨constructible ξ, c_mem_cAdd (le_max_right _ _) (by decide)⟩,
        ⟨ZFSet.omega, omega_mem_cAdd (le_max_left _ _) (by decide)⟩,
        ⟨finSeqs (constructible ξ), constructible_subset_of_le (add_nat_le μ (by decide : 4 ≤ 10))
          (finSeqs_mem_constructible_add_four ξ)⟩,
        ⟨formSeq, constructible_subset_of_le (omega0_add_nat_le (le_max_left _ _)
          (by decide : 7 ≤ 10)) formSeq_mem_constructible_omega0_add_seven⟩,
        ⟨∅, empty_mem_constructible_iff.mpr (Ordinal.omega0_pos.trans_le
          ((le_max_left _ _).trans le_self_add))⟩]

private lemma lFullEntry_mem_constructible_add_seventeen (ξ : Ordinal.{u}) :
    pair ξ.toZFSet (pair (constructible ξ)
      (pair (finSeqs (constructible ξ)) (satTable (constructible ξ)))) ∈
      constructible (max Ordinal.omega0 ξ + (17 : ℕ)) :=
  let μ := max Ordinal.omega0 ξ
  pair_mem_constructible_add_nat (toZFSet_mem_constructible_iff.mpr
    ((le_max_right _ _).trans_lt (lt_add_nat μ (by decide : 0 < 15)))) <|
  pair_mem_constructible_add_nat (c_mem_cAdd (le_max_right _ _) (by decide : 0 < 13)) <|
  pair_mem_constructible_add_nat (constructible_subset_of_le (add_nat_le μ (by decide : 4 ≤ 11))
    (finSeqs_mem_constructible_add_four ξ)) (satTable_mem_constructible_add_eleven ξ)

private lemma lFullSeq_natCast_mem_constructible_omega0_add_eighteen (n : ℕ) :
    lFullSeq (n : Ordinal.{u}) ∈ constructible (Ordinal.omega0 + (18 : ℕ)) := by
  have hsub : lFullSeq (n : Ordinal.{u}) ⊆ constructible (Ordinal.omega0 + (17 : ℕ)) := fun p hp ↦
    let ⟨ξ, hξn, e⟩ := mem_lFullSeq_iff.mp hp
    e ▸ max_eq_left (hξn.trans (Ordinal.natCast_lt_omega0 n).le) ▸
      lFullEntry_mem_constructible_add_seventeen ξ
  have hEq : (lFullSeq (n : Ordinal.{u}) : Set ZFSet.{u}) = Set.range (fun k : Fin (n + 1) ↦
      pair (k.1 : Ordinal.{u}).toZFSet (pair (constructible (k.1 : Ordinal.{u}))
        (pair (finSeqs (constructible (k.1 : Ordinal.{u})))
          (satTable (constructible (k.1 : Ordinal.{u})))))) := by
    ext p; simp only [SetLike.mem_coe, mem_lFullSeq_iff, Set.mem_range]; refine ⟨fun ⟨ξ, hξn, hp⟩ ↦
      let ⟨k, e⟩ := Ordinal.lt_omega0.mp (hξn.trans_lt (Ordinal.natCast_lt_omega0 n))
      ⟨⟨k, Nat.lt_succ_of_le (Nat.cast_le.mp (e ▸ hξn))⟩, e ▸ hp.symm⟩,
      fun ⟨k, hp⟩ ↦ ⟨k.1, Nat.cast_le.mpr (Nat.le_of_lt_succ k.2), hp.symm⟩⟩
  exact finite_subset_mem_constructible_add_nat hsub (hEq ▸ Set.finite_range _)

/-- The constructible recursion graph `lFullSeq ξ` belongs to `constructible (max ω ξ + 21)` for
every ordinal `ξ`. -/
theorem lFullSeq_mem_constructible_add (ξ : Ordinal.{u}) :
    lFullSeq ξ ∈ constructible (max Ordinal.omega0 ξ + (21 : ℕ)) := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    rw [max_eq_left zero_le, ← Nat.cast_zero]
    exact constructible_subset_of_le (add_nat_le _ (by decide : 18 ≤ 21))
      (lFullSeq_natCast_mem_constructible_omega0_add_eighteen 0)
  | add_one η ih =>
    by_cases hηω : η < Ordinal.omega0
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hηω
      have hlt : (n : Ordinal.{u}) + 1 < Ordinal.omega0 := by
        rw [← Nat.cast_one, ← Nat.cast_add]; exact Ordinal.natCast_lt_omega0 _
      rw [max_eq_left hlt.le, ← Nat.cast_one, ← Nat.cast_add]
      exact constructible_subset_of_le (add_nat_le _ (by decide : 18 ≤ 21))
        (lFullSeq_natCast_mem_constructible_omega0_add_eighteen (n + 1))
    · have hωη := not_lt.mp hηω; have hω1 : Ordinal.omega0 ≤ η + 1 := hωη.trans (Order.le_succ η)
      rw [max_eq_right hω1]; rw [max_eq_right hωη] at ih
      have h17 := lFullEntry_mem_constructible_add_seventeen (η + 1); rw [max_eq_right hω1] at h17
      have hEq : lFullSeq (η + 1) = insert (pair (η + 1).toZFSet (pair (constructible (η + 1))
          (pair (finSeqs (constructible (η + 1))) (satTable (constructible (η + 1))))))
          (lFullSeq η) := ZFSet.ext fun p ↦ by
        simp only [mem_insert_iff, mem_lFullSeq_iff]
        exact ⟨fun ⟨ζ, hζ, hp⟩ ↦ (lt_or_eq_of_le hζ).elim
            (fun hlt ↦ Or.inr ⟨ζ, Order.le_of_lt_succ hlt, hp⟩) (fun heq ↦ Or.inl (heq ▸ hp)),
          fun h ↦ h.elim (fun hp ↦ ⟨η + 1, le_rfl, hp⟩)
            fun ⟨ζ, hζ, hp⟩ ↦ ⟨ζ, hζ.trans (Order.le_succ η), hp⟩⟩
      rw [show (21 : ℕ) = 20 + 1 from rfl, Nat.cast_add, Nat.cast_one, ← add_assoc, hEq]
      exact insert_mem_constructible_add_one
        (constructible_subset_of_le (add_nat_le (η + 1) (by decide : 17 ≤ 20)) h17)
        (by rwa [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_comm 1 20])
  | limit l hl ih =>
    have hωl := omega0_le_of_isSuccLimit hl; rw [max_eq_right hωl]
    let S : ZFSet.{u} :=
      if l = Ordinal.omega0 then constructible (Ordinal.omega0 + (18 : ℕ)) else constructible l
    have hS19 : S ∈ constructible (l + (19 : ℕ)) := by
      rcases eq_or_lt_of_le hωl with rfl | hlt
      · simpa only [S, ↓reduceIte] using
          constructible_mem_constructible_iff.mpr (add_nat_lt _ (by decide : 18 < 19))
      · simpa only [S, hlt.ne', ↓reduceIte] using c_mem_cAdd (le_refl l) (by decide : 0 < 19)
    have hltS : ∀ ζ < l, lFullSeq ζ ∈ S := fun ζ hζl ↦ by
      rcases eq_or_lt_of_le hωl with rfl | hlt
      · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hζl
        simpa [S] using lFullSeq_natCast_mem_constructible_omega0_add_eighteen n
      · simpa only [S, hlt.ne', ↓reduceIte] using constructible_subset_of_le
          (isSuccLimit_add_nat_lt hl (max_lt hlt hζl) 21).le (ih ζ hζl)
    let U : ZFSet.{u} := (constructible (l + (19 : ℕ))).sep (fun p ↦
      ∃ F ∈ S, ∃ ν ∈ l.toZFSet, IsLFullSeq ZFSet.omega formSeq formAll ∅ ν F ∧ p ∈ F)
    have hU20 : U ∈ constructible (l + (20 : ℕ)) := sep_mem_constructible_add_nat (α := l)
      (k := 19) (IsD0.bdEx 1 <| IsD0.bdEx 3 <|
        (isD0_isLFullSeq.relabel ![5, 6, 7, 8, 0, 1]).and (IsD0.of_mem 2 1))
      ![⟨S, hS19⟩,
        ⟨l.toZFSet, toZFSet_mem_constructible_iff.mpr (lt_add_nat l (by decide : 0 < 19))⟩,
        ⟨ZFSet.omega, omega_mem_cAdd hωl (by decide)⟩,
        ⟨formSeq, constructible_subset_of_le (omega0_add_nat_le hωl (by decide : 7 ≤ 19))
          formSeq_mem_constructible_omega0_add_seven⟩,
        ⟨formAll, constructible_subset_of_le (omega0_add_nat_le hωl (by decide : 8 ≤ 19))
          formAll_mem_constructible_omega0_add_eight⟩,
        ⟨∅, empty_mem_constructible_iff.mpr (hl.pos.trans (lt_add_nat l (by decide : 0 < 19)))⟩]
    have h17 := lFullEntry_mem_constructible_add_seventeen l; rw [max_eq_right hωl] at h17
    have hEq : lFullSeq l = insert (pair l.toZFSet (pair (constructible l)
        (pair (finSeqs (constructible l)) (satTable (constructible l))))) U := by
      ext p; simp only [mem_insert_iff, mem_lFullSeq_iff, U, mem_sep]; constructor
      · rintro ⟨ζ, hζl, rfl⟩; rcases eq_or_lt_of_le hζl with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨constructible_subset_of_le ((add_le_add (max_le hωl hlt.le) le_rfl).trans
              (add_nat_le l (by decide : 17 ≤ 19))) (lFullEntry_mem_constructible_add_seventeen ζ),
            lFullSeq ζ, hltS ζ hlt, ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt,
            isLFullSeq_iff.mpr ⟨ζ, rfl, rfl⟩, mem_lFullSeq_iff.mpr ⟨ζ, le_rfl, rfl⟩⟩
      · rintro (rfl | ⟨_, _, _, _, hν, hF, hpF⟩)
        · exact ⟨l, le_rfl, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := isLFullSeq_iff.mp hF
          obtain ⟨ζ, hζ, rfl⟩ := mem_lFullSeq_iff.mp hpF
          exact ⟨ζ, hζ.trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hν).le, rfl⟩
    rw [show (21 : ℕ) = 20 + 1 from rfl, Nat.cast_add, Nat.cast_one, ← add_assoc, hEq]
    exact insert_mem_constructible_add_one
      (constructible_subset_of_le (add_nat_le l (by decide : 17 ≤ 20)) h17) hU20

end ZFSet
