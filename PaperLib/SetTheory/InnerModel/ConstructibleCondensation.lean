module

public import PaperLib.SetTheory.InnerModel.ConstructibleCoding
import PaperLib.SetTheory.InnerModel.MostowskiCollapse

/-!
# Gödel Condensation for Limit Stages $L_\beta$ of the Constructible Hierarchy

Develops Gödel's Condensation Lemma directly for limit stages `L_β = ZFSet.constructible β`
(`IsSuccLimit β`) over `ZFSet.{u}` under standard Lean axioms:

1. **Strict $\Sigma_1$ condensation (`ZFSet.constructible_condensation_of_sigma1`)**: if `β` is a
   limit ordinal, `M` is a transitive set, and `π : (M, ∈) → (constructible β, ∈)` preserves all
   $\Delta_0$, $\exists \Delta_0$, and $\exists \exists \Delta_0$ formulas, then
   `M = constructible γ` for a unique ordinal `γ ≤ β`.
2. **Mostowski collapse of elementary substructures**:
   `ZFSet.exists_constructible_iso_of_elementarySubstructure` and
   `ZFSet.constructible_condensation` show that every `FirstOrder.Language.ElementarySubstructure`
   `X` of `(constructible β, ∈)` collapses isomorphically onto `(constructible γ, ∈)` for a
   unique ordinal `γ ≤ β` (which is itself a limit ordinal), fixing every element of any
   transitive subset `T ⊆ X` and every `A ∈ X` with `A ⊆ T`.
3. **Non-degenerate witnesses**: `ZFSet.constructible_condensation_top_omega0` and
   `ZFSet.constructible_condensation_self_witness`.

## Main declarations

* `ZFSet.constructible_condensation_of_sigma1`
* `ZFSet.exists_constructible_iso_of_elementarySubstructure`
* `ZFSet.constructible_condensation`
* `ZFSet.constructible_condensation_self_witness`
* `ZFSet.constructible_condensation_top_omega0`
-/

public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Strict $\Sigma_1$ Condensation Helpers -/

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

private lemma lt_add_nat (α : Ordinal.{u}) {n : ℕ} (hn : 0 < n) : α < α + (n : Ordinal.{u}) := by
  simpa using (add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hn)

private lemma add_nat_lt (α : Ordinal.{u}) {m n : ℕ} (h : m < n) :
    α + (m : Ordinal.{u}) < α + (n : Ordinal.{u}) :=
  (add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr h)

private lemma omega0_add_nat_le {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) {m n : ℕ}
    (h : m ≤ n) : Ordinal.omega0 + (m : Ordinal.{u}) ≤ α + (n : Ordinal.{u}) :=
  add_le_add hα (Nat.cast_le.mpr h)

private lemma pair_mem_left_right_tr {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : pair a b ∈ M) : a ∈ M ∧ b ∈ M :=
  ⟨hM.mem_of_mem (x := ({a} : ZFSet.{u})) (hM.mem_of_mem h (by simp [pair]))
      (mem_singleton.mpr rfl),
    hM.mem_of_mem (x := ({a, b} : ZFSet.{u})) (hM.mem_of_mem h (by simp [pair])) (by simp)⟩

private def StrictSigma1Elem (M N : ZFClass.{u}) (π : ZFSet.{u} → ZFSet.{u})
    (hmap : ∀ x ∈ M, π x ∈ N) : Prop :=
  ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k) (xs : Fin k → M),
    (φ.IsDelta0 ∨
      (∃ ψ : Language.set.BoundedFormula Empty (k + 1), ψ.IsDelta0 ∧ φ = ψ.ex) ∨
      (∃ ψ : Language.set.BoundedFormula Empty (k + 2), ψ.IsDelta0 ∧ φ = ψ.ex.ex)) →
    (φ.Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : N)))

private lemma isD0_realize_subtype_iff {T : ZFClass.{u}} (hT : T.IsTransitiveClass)
    {k : ℕ} (θ : Language.set.BoundedFormula Empty k) (hθ : θ.IsDelta0)
    {P : (Fin k → ZFSet.{u}) → Prop} (hθR : ∀ xs, P xs ↔ θ.Realize Empty.elim xs)
    (ys : Fin k → T) : θ.Realize Empty.elim ys ↔ P (fun i ↦ (ys i).1) := by
  have habs := hθ.realize_subtype_iff hT Empty.elim ys
  rw [(funext fun e ↦ e.elim : Subtype.val ∘ (Empty.elim : Empty → T) = Empty.elim),
    ← hθR] at habs
  exact habs.symm

private lemma isD0_transfer_iff {M N : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hN : N.IsTransitiveClass) {π : ZFSet.{u} → ZFSet.{u}} {hmap : ∀ x ∈ M, π x ∈ N}
    (helem : StrictSigma1Elem M N π hmap) {k : ℕ} {P : (Fin k → ZFSet.{u}) → Prop}
    (hP : IsD0 k P) (xs : Fin k → M) : P (fun i ↦ (xs i).1) ↔ P (fun i ↦ π (xs i).1) := by
  obtain ⟨θ, hθD0, hθR⟩ := hP.toBoundedFormula
  exact (isD0_realize_subtype_iff hM θ hθD0 hθR xs).symm.trans <|
    (helem θ xs (Or.inl hθD0)).trans <|
    isD0_realize_subtype_iff hN θ hθD0 hθR (fun i ↦ ⟨π (xs i).1, hmap _ (xs i).2⟩)

private lemma isD0_pullback_ex {M N : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hN : N.IsTransitiveClass) {π : ZFSet.{u} → ZFSet.{u}} {hmap : ∀ x ∈ M, π x ∈ N}
    (helem : StrictSigma1Elem M N π hmap) {k : ℕ} {P : (Fin (k + 1) → ZFSet.{u}) → Prop}
    (hP : IsD0 (k + 1) P) (xs : Fin k → M) {y : ZFSet.{u}} (hyN : y ∈ N)
    (hyP : P (Fin.snoc (α := fun _ ↦ ZFSet.{u}) (fun i ↦ π (xs i).1) y)) :
    ∃ x ∈ M, P (Fin.snoc (α := fun _ ↦ ZFSet.{u}) (fun i ↦ (xs i).1) x) := by
  obtain ⟨θ, hθD0, hθR⟩ := hP.toBoundedFormula
  have hfn {T : ZFClass.{u}} (ys : Fin k → T) (a : T) :
      (fun i ↦ (Fin.snoc (α := fun _ ↦ T) ys a i).1) =
        Fin.snoc (α := fun _ ↦ ZFSet.{u}) (fun i ↦ (ys i).1) a.1 :=
    funext fun i ↦ by cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have hN' : θ.ex.Realize Empty.elim (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : N)) :=
    BoundedFormula.realize_ex.mpr ⟨⟨y, hyN⟩,
      (isD0_realize_subtype_iff hN θ hθD0 hθR _).mpr ((hfn _ ⟨y, hyN⟩).symm ▸ hyP)⟩
  obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.mp
    ((helem θ.ex xs (Or.inr (Or.inl ⟨θ, hθD0, rfl⟩))).mpr hN')
  exact ⟨x.1, x.2, (hfn xs x) ▸ (isD0_realize_subtype_iff hM θ hθD0 hθR _).mp hx⟩

private lemma isD0_pullback_ex0 {M N : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hN : N.IsTransitiveClass) {π : ZFSet.{u} → ZFSet.{u}} {hmap : ∀ x ∈ M, π x ∈ N}
    (helem : StrictSigma1Elem M N π hmap) {P : (Fin 1 → ZFSet.{u}) → Prop} (hP : IsD0 1 P)
    {y : ZFSet.{u}} (hyN : y ∈ N) (hyP : P ![y]) : ∃ x ∈ M, P ![x] := by
  have hfn (z : ZFSet.{u}) : Fin.snoc (α := fun _ ↦ ZFSet.{u}) Fin.elim0 z = ![z] := funext
    fun i ↦ by cases i using Fin.lastCases with | last => rfl | cast j => exact j.elim0
  obtain ⟨x, hx, h⟩ := isD0_pullback_ex hM hN helem hP Fin.elim0 hyN (hfn y ▸ hyP)
  exact ⟨x, hx, hfn x ▸ h⟩

private lemma isD0_pullback_ex1 {M N : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hN : N.IsTransitiveClass) {π : ZFSet.{u} → ZFSet.{u}} {hmap : ∀ x ∈ M, π x ∈ N}
    (helem : StrictSigma1Elem M N π hmap) {P : (Fin 2 → ZFSet.{u}) → Prop} (hP : IsD0 2 P)
    {a : ZFSet.{u}} (haM : a ∈ M) {y : ZFSet.{u}} (hyN : y ∈ N) (hyP : P ![π a, y]) :
    ∃ x ∈ M, P ![a, x] := by
  let xs : Fin 1 → M := ![⟨a, haM⟩]
  have hsn (u v : ZFSet.{u}) (f : Fin 1 → ZFSet.{u}) (hf : f 0 = u) :
      Fin.snoc (α := fun _ ↦ ZFSet.{u}) f v = ![u, v] := funext fun i ↦ by
    cases i using Fin.lastCases with | last => rfl | cast j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _; rw [Fin.snoc_castSucc]; exact hf
  obtain ⟨x, hx, h⟩ := isD0_pullback_ex hM hN helem hP xs hyN
    ((hsn (π a) y (fun i ↦ π (xs i).1) rfl).symm ▸ hyP)
  exact ⟨x, hx, (hsn a x (fun i ↦ (xs i).1) rfl) ▸ h⟩

private lemma isD0_pullback_ex2 {M N : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hN : N.IsTransitiveClass) {π : ZFSet.{u} → ZFSet.{u}} {hmap : ∀ x ∈ M, π x ∈ N}
    (helem : StrictSigma1Elem M N π hmap) {k : ℕ} {P : (Fin (k + 2) → ZFSet.{u}) → Prop}
    (hP : IsD0 (k + 2) P) (xs : Fin k → M) {y₁ y₂ : ZFSet.{u}} (hy₁ : y₁ ∈ N) (hy₂ : y₂ ∈ N)
    (hyP : P (Fin.snoc (α := fun _ ↦ ZFSet.{u})
      (Fin.snoc (α := fun _ ↦ ZFSet.{u}) (fun i ↦ π (xs i).1) y₁) y₂)) :
    ∃ x₁ ∈ M, ∃ x₂ ∈ M, P (Fin.snoc (α := fun _ ↦ ZFSet.{u})
      (Fin.snoc (α := fun _ ↦ ZFSet.{u}) (fun i ↦ (xs i).1) x₁) x₂) := by
  obtain ⟨θ, hθD0, hθR⟩ := hP.toBoundedFormula
  have hfn {T : ZFClass.{u}} (ys : Fin k → T) (a b : T) :
      (fun i ↦ (Fin.snoc (α := fun _ ↦ T) (Fin.snoc (α := fun _ ↦ T) ys a) b i).1) =
        Fin.snoc (α := fun _ ↦ ZFSet.{u})
          (Fin.snoc (α := fun _ ↦ ZFSet.{u}) (fun i ↦ (ys i).1) a.1) b.1 :=
    funext fun i ↦ by cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]
      | cast j => cases j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have hN' : θ.ex.ex.Realize Empty.elim (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : N)) :=
    BoundedFormula.realize_ex.mpr ⟨⟨y₁, hy₁⟩, BoundedFormula.realize_ex.mpr ⟨⟨y₂, hy₂⟩,
      (isD0_realize_subtype_iff hN θ hθD0 hθR _).mpr ((hfn _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).symm ▸ hyP)⟩⟩
  obtain ⟨x₁, hx₁⟩ := BoundedFormula.realize_ex.mp
    ((helem θ.ex.ex xs (Or.inr (Or.inr ⟨θ, hθD0, rfl⟩))).mpr hN')
  obtain ⟨x₂, hx₂⟩ := BoundedFormula.realize_ex.mp hx₁
  exact ⟨x₁.1, x₁.2, x₂.1, x₂.2,
    (hfn xs x₁ x₂) ▸ (isD0_realize_subtype_iff hM θ hθD0 hθR _).mp hx₂⟩

/-! ### 2. Strict $\Sigma_1$ Condensation and Mostowski Collapse of Elementary Substructures -/

private lemma constructible_condensation_of_sigma1_aux {β : Ordinal.{u}} {M : ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hβ : IsSuccLimit β) (hM : M.IsTransitive)
    (hmap : ∀ x ∈ M, π x ∈ constructible β)
    (helem : StrictSigma1Elem (M : ZFClass.{u}) (constructible β : ZFClass.{u}) π hmap) :
    ∃ γ : Ordinal.{u}, γ ≤ β ∧ IsSuccLimit γ ∧ M = constructible γ := by
  have htrM := ZFClass.isTransitiveClass_coe_iff.mpr hM
  have htrB := ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_constructible β)
  have hωβ := omega0_le_of_isSuccLimit hβ
  rcases eq_or_lt_of_le hωβ with rfl | hωltβ
  · refine ⟨Ordinal.omega0, le_rfl, Ordinal.isSuccLimit_omega0, ZFSet.ext fun x ↦
        ⟨fun hxM ↦ ?_, fun hxL ↦ ?_⟩⟩
    · exact (show x = π x from (isD0_transfer_iff htrM htrB helem
        (isD0_eq_of_mem_constructible_omega0 (π x) (hmap x hxM)) ![⟨x, hxM⟩]).mpr rfl) ▸
        hmap x hxM
    · obtain ⟨y, hyM, hyEq⟩ := isD0_pullback_ex0 htrM htrB helem
        (isD0_eq_of_mem_constructible_omega0 x hxL) hxL rfl
      exact (show y = x from hyEq) ▸ hyM
  have hlseqB {ξ : Ordinal.{u}} (hξ : ξ < β) : lFullSeq ξ ∈ constructible β :=
    constructible_subset_of_le (isSuccLimit_add_nat_lt hβ (max_lt hωltβ hξ) 21).le
      (lFullSeq_mem_constructible_add ξ)
  have h0M : (∅ : ZFSet.{u}) ∈ M :=
    let ⟨e, heM, he⟩ := isD0_pullback_ex0 htrM htrB helem isD0_eq_empty
      (empty_mem_constructible_iff.mpr hβ.pos) rfl
    (show e = ∅ from he) ▸ heM
  have hωM : ZFSet.omega ∈ M :=
    let ⟨w, hwM, hw⟩ := isD0_pullback_ex0 htrM htrB helem isD0_isOmega
      (omega_mem_constructible_iff.mpr hωltβ) (isOmega_iff.mpr rfl)
    (isOmega_iff.mp hw) ▸ hwM
  have hπ0 : π ∅ = ∅ := (isD0_transfer_iff htrM htrB helem isD0_eq_empty ![⟨∅, h0M⟩]).mp rfl
  have hπω : π ZFSet.omega = ZFSet.omega := isOmega_iff.mp <| (isD0_transfer_iff htrM htrB helem
    isD0_isOmega ![⟨ZFSet.omega, hωM⟩]).mp (isOmega_iff.mpr rfl)
  have hFSM : formSeq ∈ M :=
    let ⟨F, hFM, hF⟩ := isD0_pullback_ex1 htrM htrB helem (isD0_isFormSeq.relabel ![0, 0, 1])
      hωM (constructible_subset_of_le (isSuccLimit_add_nat_lt hβ hωltβ 7).le
        formSeq_mem_constructible_omega0_add_seven) (by simpa [hπω] using isFormSeq_iff.mpr rfl)
    (isFormSeq_iff.mp hF) ▸ hFM
  have hπFS : π formSeq = formSeq := isFormSeq_iff.mp <| by
    simpa [hπω] using (isD0_transfer_iff htrM htrB helem (isD0_isFormSeq.relabel ![0, 0, 1])
      ![⟨ZFSet.omega, hωM⟩, ⟨formSeq, hFSM⟩]).mp (isFormSeq_iff.mpr rfl)
  have hFAM : formAll ∈ M :=
    let ⟨A, hAM, hA⟩ := isD0_pullback_ex1 htrM htrB helem isD0_isFormAll hFSM
      (constructible_subset_of_le (isSuccLimit_add_nat_lt hβ hωltβ 8).le
        formAll_mem_constructible_omega0_add_eight) (by simpa [hπFS] using isFormAll_iff.mpr rfl)
    (isFormAll_iff.mp hA) ▸ hAM
  have hπFA : π formAll = formAll := isFormAll_iff.mp <| by
    simpa [hπFS] using (isD0_transfer_iff htrM htrB helem isD0_isFormAll
      ![⟨formSeq, hFSM⟩, ⟨formAll, hFAM⟩]).mp (isFormAll_iff.mpr rfl)
  have hmem_pres {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∈ y ↔ π x ∈ π y :=
    isD0_transfer_iff htrM htrB helem (IsD0.of_mem 0 1) ![⟨x, hx⟩, ⟨y, hy⟩]
  have hord_pres {o : Ordinal.{u}} (ho : o.toZFSet ∈ M) : (π o.toZFSet).IsOrdinal :=
    (isD0_transfer_iff htrM htrB helem isD0_isOrdinal ![⟨o.toZFSet, ho⟩]).mp (isOrdinal_toZFSet o)
  have hsuccM {o : Ordinal.{u}} (ho : o.toZFSet ∈ M) : (o + 1).toZFSet ∈ M := by
    let o' := (π o.toZFSet).rank
    have hπEq : π o.toZFSet = o'.toZFSet := (hord_pres ho).toZFSet_rank_eq.symm
    have ho'1 : (o' + 1).toZFSet ∈ constructible β := toZFSet_mem_constructible_iff.mpr
      (hβ.add_one_lt (toZFSet_mem_constructible_iff.mp (hπEq ▸ hmap _ ho)))
    obtain ⟨w, hwM, hw⟩ := isD0_pullback_ex1 htrM htrB helem
      (isD0_eq_insert.relabel ![1, 0, 0]) ho ho'1 (hπEq.symm ▸ toZFSet_add_one_eq_insert o')
    exact ((show w = insert o.toZFSet o.toZFSet from hw).trans
      (toZFSet_add_one_eq_insert o).symm) ▸ hwM
  have hsnoc5 (v : Fin 5 → ZFSet.{u}) (a : ZFSet.{u}) :
      Fin.snoc (α := fun _ ↦ ZFSet.{u}) v a = ![v 0, v 1, v 2, v 3, v 4, a] := funext fun i ↦ by
    cases i using Fin.lastCases with | last => rfl | cast j =>
      rw [Fin.snoc_castSucc]; match j with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl
  have hsnoc6 (v : Fin 5 → ZFSet.{u}) (a b : ZFSet.{u}) :
      Fin.snoc (α := fun _ ↦ ZFSet.{u}) (Fin.snoc (α := fun _ ↦ ZFSet.{u}) v a) b =
        ![v 0, v 1, v 2, v 3, v 4, a, b] := funext fun i ↦ by
    cases i using Fin.lastCases with | last => rfl | cast j =>
      rw [Fin.snoc_castSucc, hsnoc5]; match j with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  let mkXs (x : ZFSet.{u}) (hx : x ∈ M) : Fin 5 → M :=
    ![⟨ZFSet.omega, hωM⟩, ⟨formSeq, hFSM⟩, ⟨formAll, hFAM⟩, ⟨∅, h0M⟩, ⟨x, hx⟩]
  have hxsπ (x : ZFSet.{u}) (hx : x ∈ M) :
      (fun i ↦ π (mkXs x hx i).1) = ![ZFSet.omega, formSeq, formAll, ∅, π x] :=
    funext fun i ↦ by
      match i with
      | ⟨0, _⟩ => exact hπω
      | ⟨1, _⟩ => exact hπFS
      | ⟨2, _⟩ => exact hπFA
      | ⟨3, _⟩ => exact hπ0
      | ⟨4, _⟩ => rfl
  have hlseqM {o : Ordinal.{u}} (ho : o.toZFSet ∈ M) : lFullSeq o ∈ M := by
    let o' := (π o.toZFSet).rank
    have hπEq : π o.toZFSet = o'.toZFSet := (hord_pres ho).toZFSet_rank_eq.symm
    have ho'lt : o' < β := toZFSet_mem_constructible_iff.mp (hπEq ▸ hmap _ ho)
    obtain ⟨F, hFM, hF⟩ := isD0_pullback_ex htrM htrB helem isD0_isLFullSeq
      (mkXs o.toZFSet ho) (hlseqB ho'lt)
      (by rw [hxsπ _ ho, hsnoc5]; exact isLFullSeq_iff.mpr ⟨o', hπEq, rfl⟩)
    obtain ⟨_, hoEq, hFEq⟩ := isLFullSeq_iff.mp (hsnoc5 _ _ ▸ hF)
    exact (hFEq.trans (congrArg lFullSeq (Ordinal.toZFSet_injective hoEq).symm)) ▸ hFM
  have hmem_L : ∀ x ∈ M, ∃ o : Ordinal.{u}, o.toZFSet ∈ M ∧ x ∈ constructible o := fun x hxM ↦ by
    have hπB := hmap x hxM; rw [constructible_of_isSuccLimit hβ, mem_iUnion] at hπB
    obtain ⟨⟨ξ, hξβ⟩, hπξ⟩ := hπB
    obtain ⟨ν, hνM, F, _, hF⟩ := isD0_pullback_ex2 htrM htrB helem isD0_inLStage (mkXs x hxM)
      (toZFSet_mem_constructible_iff.mpr hξβ) (hlseqB hξβ)
      (by rw [hxsπ x hxM, hsnoc6]; exact inLStage_iff.mpr ⟨ξ, rfl, rfl, hπξ⟩)
    obtain ⟨o, hνEq, _, hxo⟩ := inLStage_iff.mp (hsnoc6 _ _ _ ▸ hF); exact ⟨o, hνEq ▸ hνM, hxo⟩
  have hexOut : {o : Ordinal.{u} | o.toZFSet ∉ M}.Nonempty := ⟨M.rank, fun h ↦
    (Ordinal.rank_toZFSet (o := M.rank) ▸ rank_lt_of_mem h).false⟩
  let γ : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) _ hexOut
  have hγNot : γ.toZFSet ∉ M := WellFounded.min_mem _ _ hexOut
  have hγMem (o : Ordinal.{u}) : o.toZFSet ∈ M ↔ o < γ := ⟨fun ho ↦ by
    by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    exacts [hγNot ho, hγNot (hM.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) ho)],
    fun hlt ↦ by by_contra hnot; exact WellFounded.not_lt_min _ _ hnot hlt⟩
  have hγLim : IsSuccLimit γ := Ordinal.isSuccLimit_iff.mpr
    ⟨((hγMem 0).mp (Ordinal.toZFSet_zero ▸ h0M)).ne', Order.isSuccPrelimit_iff_succ_lt.mpr
      fun o ho ↦ (hγMem (o + 1)).mp (hsuccM ((hγMem o).mpr ho))⟩
  have hMeq : M = constructible γ := ZFSet.ext fun x ↦ ⟨fun hxM ↦
    let ⟨o, hoM, hxo⟩ := hmem_L x hxM; constructible_subset_of_le ((hγMem o).mp hoM).le hxo,
    fun hxL ↦ by
      rw [constructible_of_isSuccLimit hγLim, mem_iUnion] at hxL; obtain ⟨⟨o, hoγ⟩, hxo⟩ := hxL
      have hvalM := (pair_mem_left_right_tr htrM (htrM.mem_of_mem
        (hlseqM ((hγMem o).mpr hoγ)) (mem_lFullSeq_iff.mpr ⟨o, le_rfl, rfl⟩))).2
      exact hM.mem_trans hxo (pair_mem_left_right_tr htrM hvalM).1⟩
  have hle_ord : ∀ o : Ordinal.{u}, o < γ → o ≤ (π o.toZFSet).rank := fun o ↦ by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro hoγ; refine le_of_forall_lt fun ξ hξo ↦
        (ih ξ hξo (hξo.trans hoγ)).trans_lt (rank_lt_of_mem ?_)
      exact (hmem_pres ((hγMem ξ).mpr (hξo.trans hoγ)) ((hγMem o).mpr hoγ)).mp
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo)
  have hγβ : γ ≤ β := le_of_forall_lt fun o hoγ ↦ by
    have hoM := (hγMem o).mpr hoγ
    have hπ := hmap _ hoM
    rw [← (hord_pres hoM).toZFSet_rank_eq] at hπ
    exact (hle_ord o hoγ).trans_lt (toZFSet_mem_constructible_iff.mp hπ)
  exact ⟨γ, hγβ, hγLim, hMeq⟩

/-- **Strict $\Sigma_1$ Gödel Condensation**: if `β` is a limit ordinal, `M` is a transitive set,
and `π : (M, ∈) → (constructible β, ∈)` preserves all $\Delta_0$, $\exists \Delta_0$, and
$\exists \exists \Delta_0$ formulas, then `M = constructible γ` for a unique ordinal `γ ≤ β`. -/
theorem constructible_condensation_of_sigma1 {β : Ordinal.{u}} {M : ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hβ : IsSuccLimit β) (hM : M.IsTransitive)
    (hmap : ∀ x ∈ M, π x ∈ constructible β)
    (helem : ∀ ⦃k : ℕ⦄ (φ : Language.set.BoundedFormula Empty k)
      (xs : Fin k → (M : ZFClass.{u})),
      (φ.IsDelta0 ∨
        (∃ ψ : Language.set.BoundedFormula Empty (k + 1), ψ.IsDelta0 ∧ φ = ψ.ex) ∨
        (∃ ψ : Language.set.BoundedFormula Empty (k + 2), ψ.IsDelta0 ∧ φ = ψ.ex.ex)) →
      (φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim
          (fun i ↦ (⟨π (xs i).1, hmap _ (xs i).2⟩ : (constructible β : ZFClass.{u}))))) :
    ∃! γ : Ordinal.{u}, γ ≤ β ∧ M = constructible γ :=
  let ⟨γ, hγβ, _, hMeq⟩ := constructible_condensation_of_sigma1_aux hβ hM hmap helem
  ⟨γ, ⟨hγβ, hMeq⟩, fun _ ⟨_, hEq'⟩ ↦ constructible_injective (hEq'.symm.trans hMeq)⟩

/-- **Mostowski collapse of an elementary substructure of `(constructible β, ∈)`**: for any limit
ordinal `β` and elementary substructure `X ≺ (constructible β, ∈)`, the transitive collapse of
`(X, ∈)` equals `(constructible γ, ∈)` for a limit ordinal `γ ≤ β`, via an
$\mathcal{L}_{\in}$-isomorphism `e : constructible γ ≃[Language.set] X` fixing every member of any
transitive `T ⊆ X` and every `A ∈ X` with `A ⊆ T`. -/
theorem exists_constructible_iso_of_elementarySubstructure {β : Ordinal.{u}} (hβ : IsSuccLimit β)
    (X : Language.set.ElementarySubstructure (constructible β : ZFClass.{u})) :
    ∃ (γ : Ordinal.{u}) (e : (constructible γ : ZFClass.{u}) ≃[Language.set] X),
      γ ≤ β ∧ IsSuccLimit γ ∧
      ∀ (T : ZFSet.{u}), T.IsTransitive → (∀ t ∈ T, ∃ h : t ∈ constructible β, ⟨t, h⟩ ∈ X) →
        (∀ t ∈ T, ∃ hγ : t ∈ constructible γ, (e ⟨t, hγ⟩).1.1 = t) ∧
        ∀ (A : ZFSet.{u}) (hAβ : A ∈ constructible β),
          ⟨A, hAβ⟩ ∈ X → A ⊆ T → ∃ hAγ : A ∈ constructible γ, (e ⟨A, hAγ⟩).1.1 = A := by
  classical
  let XType : Type (u + 1) := X
  let r : XType → XType → Prop := fun x y ↦ x.1.1 ∈ y.1.1
  have hwf : WellFounded r :=
    wellFounded_of_rel_imp_mem (f := fun x : XType ↦ x.1.1) fun _ _ h ↦ h
  have hsmall : Small.{u} XType :=
    have _ := ZFSet.small_coe (constructible β)
    small_of_injective (β := (constructible β : ZFClass.{u})) Subtype.val_injective
  have hsmall_pred : ∀ a : XType, Small.{u} {b : XType // r b a} :=
    small_predecessors_of_injective_of_rel_imp_mem
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) fun _ _ h ↦ h
  have hext : Relation.IsExtensional r := Relation.isExtensional_iff.mpr fun a b hab ↦ by
    let φExt : Language.set.BoundedFormula Empty 2 :=
      ((Term.bdMem (&2) (&0)).iff (Term.bdMem (&2) (&1))).all.imp ((&0).bdEqual (&1))
    have hB : φExt.Realize Empty.elim ![a.1, b.1] := by
      simp only [φExt, Term.realize_bdMem, BoundedFormula.realize_imp, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, ZFClass.relMap_memSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
      exact fun hall ↦ ZFSet.ext fun z ↦
        ⟨fun hza ↦ (hall ⟨z, (isTransitive_constructible β).mem_trans hza a.1.2⟩).mp hza,
         fun hzb ↦ (hall ⟨z, (isTransitive_constructible β).mem_trans hzb b.1.2⟩).mpr hzb⟩
    have hX := (X.subtype.map_boundedFormula φExt Empty.elim ![a, b]).mp (by
      rw [(funext fun e ↦ e.elim : (X.subtype ∘ (Empty.elim : Empty → X)) = Empty.elim),
        (funext fun i ↦ match i with | 0 | 1 => rfl : (X.subtype ∘ ![a, b]) = ![a.1, b.1])]
      exact hB)
    simp only [φExt, Term.realize_bdMem, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual] at hX
    exact hX hab
  let M : ZFSet.{u} := @mostowskiCollapseSet.{u, u + 1} XType r hwf hsmall
  have hMtr : M.IsTransitive := @isTransitive_mostowskiCollapseSet XType r hwf hsmall
  let rIso := @mostowskiCollapseRelIso.{u, u + 1} XType r hwf hsmall hext
  let eM : (M : ZFClass.{u}) ≃[Language.set] X :=
    { toEquiv := rIso.toEquiv.symm, map_fun' := @fun _ f _ ↦ isEmptyElim f
      map_rel' := @fun _ R _ ↦ by cases R; exact rIso.symm.map_rel_iff }
  let π : ZFSet.{u} → ZFSet.{u} := fun z ↦ if hz : z ∈ M then (eM ⟨z, hz⟩).1.1 else ∅
  have hπB : ∀ x ∈ M, π x ∈ constructible β := fun x hx ↦ by
    simp only [π, hx, ↓reduceDIte]; exact (eM ⟨x, hx⟩).1.2
  have hπ_elem : StrictSigma1Elem (M : ZFClass.{u}) (constructible β : ZFClass.{u}) π hπB := by
    intro k φ xs _
    have h1 := (FirstOrder.Language.StrongHomClass.realize_boundedFormula eM φ
      (v := (Empty.elim : Empty → (M : ZFClass.{u}))) (xs := xs)).symm
    have h2 := (X.subtype.map_boundedFormula φ Empty.elim (eM ∘ xs)).symm
    rw [(funext fun e ↦ e.elim : (eM ∘ (Empty.elim : Empty → (M : ZFClass.{u}))) = Empty.elim)]
      at h1
    rw [(funext fun e ↦ e.elim : (X.subtype ∘ (Empty.elim : Empty → X)) = Empty.elim),
      (funext fun i ↦ Subtype.ext (by simp [π]) : (X.subtype ∘ (eM ∘ xs)) =
        fun i ↦ (⟨π (xs i).1, hπB _ (xs i).2⟩ : (constructible β : ZFClass.{u})))] at h2
    exact h1.trans h2
  obtain ⟨γ, hγβ, hγLim, hMeq⟩ := constructible_condensation_of_sigma1_aux hβ hMtr hπB hπ_elem
  let eCast : (constructible γ : ZFClass.{u}) ≃[Language.set] (M : ZFClass.{u}) :=
    { toFun := fun x ↦ ⟨x.1, hMeq.symm ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hMeq ▸ x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_fun' := @fun _ f _ ↦ isEmptyElim f, map_rel' := @fun _ R _ ↦ by cases R; rfl }
  refine ⟨γ, eM.comp eCast, hγβ, hγLim, fun T hTtr hTX ↦ ?_⟩
  have hfixT : ∀ (t : ZFSet.{u}) (htT : t ∈ T),
      @mostowskiCollapse.{u, u + 1} XType r hwf hsmall_pred
        ⟨⟨t, (hTX t htT).1⟩, (hTX t htT).2⟩ = t := fun t ↦ by
    induction h : t.rank using WellFoundedLT.induction generalizing t with
    | ind rk ih =>
      intro htT; ext z; rw [@mem_mostowskiCollapse_iff XType r hwf hsmall_pred]
      exact ⟨fun ⟨a, hat, e⟩ ↦
          e ▸ (ih a.1.1.rank (h ▸ rank_lt_of_mem hat)
            a.1.1 rfl (hTtr.mem_trans hat htT)).symm ▸ hat,
        fun hzt ↦ let hzT := hTtr.mem_trans hzt htT
          ⟨⟨⟨z, (hTX z hzT).1⟩, (hTX z hzT).2⟩, hzt, ih z.rank (h ▸ rank_lt_of_mem hzt) z rfl hzT⟩⟩
  have hcoll (a : XType) (hc : @mostowskiCollapse.{u, u + 1} XType r hwf hsmall_pred a = a.1.1) :
      ∃ hγ : a.1.1 ∈ constructible γ, ((eM.comp eCast) ⟨a.1.1, hγ⟩).1.1 = a.1.1 := by
    have haM : a.1.1 ∈ M := hc ▸ @mostowskiCollapse_mem_mostowskiCollapseSet XType r hwf hsmall a
    have h2 : rIso.symm ⟨a.1.1, haM⟩ = a := by
      convert @mostowskiCollapseRelIso_symm_apply.{u, u + 1} XType r hwf hsmall hext a
        (hc.symm ▸ haM) using 2
      exact Subtype.ext hc.symm
    exact ⟨hMeq ▸ haM, congrArg (fun x : XType ↦ x.1.1) h2⟩
  refine ⟨fun t htT ↦ hcoll ⟨⟨t, (hTX t htT).1⟩, (hTX t htT).2⟩ (hfixT t htT),
    fun A hAβ hAX hAT ↦ hcoll ⟨⟨A, hAβ⟩, hAX⟩ (ZFSet.ext fun z ↦ ?_)⟩
  rw [@mem_mostowskiCollapse_iff XType r hwf hsmall_pred]
  exact ⟨fun ⟨a, haA, hza⟩ ↦ hza ▸ (hfixT a.1.1 (hAT haA)).symm ▸ haA,
    fun hzA ↦ ⟨⟨⟨z, (hTX z (hAT hzA)).1⟩, (hTX z (hAT hzA)).2⟩, hzA, hfixT z (hAT hzA)⟩⟩

/-- **Gödel's Condensation Lemma**: for every limit ordinal `β` and elementary substructure
`X ≺ (constructible β, ∈)`, there exists a unique ordinal `γ ≤ β` such that `(constructible γ, ∈)`
is $\mathcal{L}_{\in}$-isomorphic to `X`. -/
theorem constructible_condensation {β : Ordinal.{u}} (hβ : IsSuccLimit β)
    (X : Language.set.ElementarySubstructure (constructible β : ZFClass.{u})) :
    ∃! γ : Ordinal.{u}, γ ≤ β ∧
      Nonempty ((constructible γ : ZFClass.{u}) ≃[Language.set] X) := by
  obtain ⟨γ, e, hγβ, _⟩ := exists_constructible_iso_of_elementarySubstructure hβ X
  refine ⟨γ, ⟨hγβ, ⟨e⟩⟩, fun γ' ⟨_, ⟨e'⟩⟩ ↦ ?_⟩
  let ψ := e.symm.comp e'
  let eRel : Subrel (· ∈ ·) (· ∈ constructible γ') ≃r Subrel (· ∈ ·) (· ∈ constructible γ) :=
    { toFun := fun x ↦ ⟨(ψ ⟨x.1, x.2⟩).1, (ψ ⟨x.1, x.2⟩).2⟩
      invFun := fun y ↦ ⟨(ψ.symm ⟨y.1, y.2⟩).1, (ψ.symm ⟨y.1, y.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (ψ.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val (ψ.apply_symm_apply ⟨y.1, y.2⟩))
      map_rel_iff' := @fun a b ↦ by
        have h := @ψ.map_rel' 2 Language.memSymb ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩]
        simp only [ZFClass.relMap_memSymb, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        exact h }
  exact constructible_injective
    ((isTransitive_constructible γ').eq_and_relIso_apply_eq (isTransitive_constructible γ) eRel).1

/-! ### 3. Non-Degenerate Condensation Witnesses -/

/-- Non-degenerate witness for `ZFSet.constructible_condensation` at an arbitrary limit ordinal
`β` and `X = ⊤`: `(constructible β, ∈) ≃ ⊤` and `β` is the unique collapsing ordinal `≤ β`. -/
theorem constructible_condensation_self_witness {β : Ordinal.{u}} (hβ : IsSuccLimit β) :
    Nonempty ((constructible β : ZFClass.{u}) ≃[Language.set]
      (⊤ : Language.set.ElementarySubstructure (constructible β : ZFClass.{u}))) ∧
    ∀ γ : Ordinal.{u}, γ ≤ β →
      Nonempty ((constructible γ : ZFClass.{u}) ≃[Language.set]
        (⊤ : Language.set.ElementarySubstructure (constructible β : ZFClass.{u}))) →
      γ = β := by
  have hself : Nonempty ((constructible β : ZFClass.{u}) ≃[Language.set]
      (⊤ : Language.set.ElementarySubstructure (constructible β : ZFClass.{u}))) :=
    ⟨{ toEquiv := (Equiv.Set.univ _).symm, map_fun' := @fun _ f _ ↦ isEmptyElim f
       map_rel' := @fun _ R _ ↦ by cases R; rfl }⟩
  exact ⟨hself, fun γ hγβ hγe ↦
    (constructible_condensation hβ ⊤).unique ⟨hγβ, hγe⟩ ⟨le_rfl, hself⟩⟩

/-- Non-degenerate witness for `ZFSet.constructible_condensation` at `X = ⊤` over `L_ω`:
`(constructible Ordinal.omega0, ∈) ≃ ⊤` and `Ordinal.omega0` is the unique collapsing ordinal
`≤ Ordinal.omega0`. -/
theorem constructible_condensation_top_omega0 :
    Nonempty ((constructible (Ordinal.omega0 : Ordinal.{u}) : ZFClass.{u}) ≃[Language.set]
      (⊤ : Language.set.ElementarySubstructure
        (constructible (Ordinal.omega0 : Ordinal.{u}) : ZFClass.{u}))) ∧
    ∀ γ : Ordinal.{u}, γ ≤ Ordinal.omega0 →
      Nonempty ((constructible γ : ZFClass.{u}) ≃[Language.set]
        (⊤ : Language.set.ElementarySubstructure
          (constructible (Ordinal.omega0 : Ordinal.{u}) : ZFClass.{u}))) →
      γ = Ordinal.omega0 :=
  constructible_condensation_self_witness Ordinal.isSuccLimit_omega0

end ZFSet
