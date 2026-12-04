module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareLevel

/-!
# Ordinal Arithmetic, Bounded Hull Suprema, and $\Sigma_1$-Singularization Level

Develops the ordinal-level machinery over `StrictHullA` needed for the canonical-sequence
construction in Jensen's $\Box_\kappa$:

1. **Transitive absoluteness & level monotonicity of `StrictHullA`**: proves
   `Delta0A.eval_congr_of_isTransitive`, `strictHullA_mono_level`,
   `strictHullA_eq_inter_of_subset_jensen`, `isSigma1SubA_of_subset_jensen`, and
   `jensen_one_subset_strictHullA_empty`.
2. **$\Delta_0$ ordinal arithmetic inside $J_\alpha$**: proves `IsD0` and `jensen`-membership for
   next-limit ordinals (`IsLimitOrdZF`, `IsNextLimitOrdZF`), ordinal addition (`IsOrdAddIso`),
   and ordinal multiplication (`IsOrdMulIso`), giving closure of `IsSigma1SubA` hulls under `*`.
3. **Bounded hull supremum `ZFSet.hullSupOrd`**: proves `IsSuccLimit (hullSupOrd H)`,
   `IsAmenable (hullSupOrd H) (A ∩ jensen (hullSupOrd H))`, `IsMultIndec (hullSupOrd H)` inside
   multiplicatively indecomposable stages, and `hullSupOrd_iUnion`.
4. **Singularization level witness**: proves `exists_not_isRegularInJensen_succ_of_isSigma1SingA`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

private lemma exists_toZFSet_of_isOrdinal {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    ∃ α : Ordinal.{u}, x = α.toZFSet :=
  ⟨x.rank, hx.toZFSet_rank_eq.symm⟩

private lemma le_omega0_mul (α : Ordinal.{u}) : α ≤ Ordinal.omega0 * α := by
  simpa [one_mul] using mul_le_mul_left (Order.one_le_iff_pos.mpr Ordinal.omega0_pos) α

private lemma add_two_eq_succ_succ (α : Ordinal.{u}) :
    α + 2 = Order.succ (Order.succ α) := by
  rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]

private lemma lt_add_two (α : Ordinal.{u}) : α < α + 2 := by
  rw [add_two_eq_succ_succ]
  exact (Order.lt_succ α).trans (Order.lt_succ (Order.succ α))

private lemma pos_add_two (α : Ordinal.{u}) : 0 < α + 2 :=
  (zero_le : (0 : Ordinal.{u}) ≤ α).trans_lt (lt_add_two α)

private lemma pos_add_one (α : Ordinal.{u}) : 0 < α + 1 :=
  (zero_le : (0 : Ordinal.{u}) ≤ α).trans_lt (Order.succ_eq_add_one α ▸ Order.lt_succ α)

private lemma le_add_right_ord (a b : Ordinal.{u}) : a ≤ a + b := by simp

private lemma le_add_left_ord (a b : Ordinal.{u}) : b ≤ a + b := by simp

private lemma lt_mul_of_lt_succ_right {a j i b : Ordinal.{u}} (hi : i < a) (hj : j < b) :
    a * j + i < a * b := by
  have h1 : a * j + i < a * j + a := add_lt_add_right hi (a * j)
  have h2 : a * j + a ≤ a * b := by
    calc a * j + a = a * Order.succ j := by rw [Order.succ_eq_add_one, mul_add, mul_one]
      _ ≤ a * b := mul_le_mul_right (Order.succ_le_of_lt hj) a
  exact h1.trans_le h2

private lemma isD0_fst_of_pair :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ b, xs 0 = pair (xs 1) b) := by
  have h1 := IsD0.bdEx_eq_pair (n := 2) 0 (IsD0.of_eq 0 3)
  refine h1.congr fun xs ↦ ⟨fun ⟨b, hEq⟩ ↦ ⟨xs 1, b, hEq, rfl⟩,
    fun ⟨a', b, hEq, ha'⟩ ↦ ⟨b, by change a' = xs 1 at ha'; rw [hEq, ha']⟩⟩

private lemma isD0_snd_fst_of_pair :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ F R, xs 0 = pair F (pair (xs 1) R)) := by
  have h1 := IsD0.bdEx_eq_pair (n := 2) 0 <| IsD0.bdEx_eq_pair 1 <| IsD0.of_eq 0 5
  refine h1.congr fun xs ↦ ⟨fun ⟨F, R, hEq⟩ ↦ ⟨F, pair (xs 1) R, hEq, xs 1, R, rfl, rfl⟩,
    fun ⟨F, P, hEq, S, R, hP, hS⟩ ↦ ⟨F, R, by
      change P = pair S R at hP; change S = xs 1 at hS
      rw [hEq, hP, hS]⟩⟩

/-! ### 1. Transitive Absoluteness, Level Monotonicity, and $J_1 \subseteq H_1(\emptyset)$ -/

/-- `Delta0A` truth is invariant under changing the predicate `A` outside a transitive set `T`
containing all variable assignments. -/
theorem Delta0A.eval_congr_of_isTransitive {T : ZFSet.{u}} (hT : T.IsTransitive)
    {A₁ A₂ : Set ZFSet.{u}} (hA : ∀ x ∈ T, x ∈ A₁ ↔ x ∈ A₂) :
    ∀ {n : ℕ} (φ : Delta0A n) {vs : Fin n → ZFSet.{u}},
      (∀ i, vs i ∈ T) → (φ.Eval A₁ vs ↔ φ.Eval A₂ vs)
  | _, .falsum, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .pred i, vs, hvs => hA (vs i) (hvs i)
  | _, .imp φ₁ φ₂, vs, hvs =>
      imp_congr (Delta0A.eval_congr_of_isTransitive hT hA φ₁ hvs)
        (Delta0A.eval_congr_of_isTransitive hT hA φ₂ hvs)
  | _, .bdAll b ψ, vs, hvs => by
      simp only [Delta0A.eval_bdAll]
      refine forall_congr' fun z ↦ imp_congr_right fun hzb ↦ ?_
      have hzT : z ∈ T := hT.mem_trans hzb (hvs b)
      exact Delta0A.eval_congr_of_isTransitive hT hA ψ fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hzT
        | cast j => simpa using hvs j

/-- Level monotonicity of `StrictHullA`: passing to a larger stage `τ₂ ≥ τ₁` with agreeing
predicate only enlarges the strict $\Sigma_1$-hull. -/
theorem strictHullA_mono_level {τ₁ τ₂ : Ordinal.{u}} {A₁ A₂ Y : Set ZFSet.{u}}
    (hle : τ₁ ≤ τ₂) (hA : ∀ x ∈ jensen τ₁, x ∈ A₁ ↔ x ∈ A₂) :
    StrictHullA τ₁ A₁ Y ⊆ StrictHullA τ₂ A₂ Y := by
  rintro y ⟨hy1, n, φ, xs, hxs, u, hu1, hev⟩
  have hsub := jensen_subset_of_le hle
  refine ⟨hsub hy1, n, φ, xs, fun i ↦ ⟨(hxs i).1, hsub (hxs i).2⟩, u, hsub hu1, ?_⟩
  exact (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ₁) hA (unifDelta0A.{u} φ)
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hu1
      | cast j =>
        cases j using Fin.lastCases with
        | last => simpa using hy1
        | cast k => simpa using (hxs k).2)).mp hev

/-- If `StrictHullA τ₂ A₂ Y ⊆ jensen τ₁` (`τ₁ ≤ τ₂`), then it coincides with the hull formed
inside the smaller stage `⟨jensen τ₁, A₁⟩` whenever `A₁` agrees with `A₂` on `jensen τ₁`. -/
theorem strictHullA_eq_inter_of_subset_jensen {τ₁ τ₂ : Ordinal.{u}} {A₁ A₂ Y : Set ZFSet.{u}}
    (hτ₂ : 0 < τ₂) (hle : τ₁ ≤ τ₂) (hA : ∀ x ∈ jensen τ₁, x ∈ A₁ ↔ x ∈ A₂)
    (hSub : ∀ x ∈ StrictHullA τ₂ A₂ Y, x ∈ jensen τ₁) :
    StrictHullA τ₁ A₁ Y = StrictHullA τ₂ A₂ Y := by
  refine Set.Subset.antisymm (strictHullA_mono_level hle hA) ?_
  intro y hyH
  have ⟨hy2, n, φ, xs, hxs, u, hu2, hev⟩ := hyH
  have hTV := strictHullA_tarskiVaught (A := A₂) (X := Y) hτ₂
  have hxsH : ∀ i, xs i ∈ StrictHullA τ₂ A₂ Y :=
    fun i ↦ subset_strictHullA hτ₂ (hxs i).1 (hxs i).2
  have hxs1 : ∀ i, xs i ∈ jensen τ₁ := fun i ↦ hSub _ (hxsH i)
  have hy1 : y ∈ jensen τ₁ := hSub y hyH
  obtain ⟨u0, hu0H, hev0⟩ := hTV.2 (n + 1) (unifDelta0A.{u} φ) (Fin.snoc xs y)
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hyH
      | cast j => simpa using hxsH j)
    ⟨u, hu2, hev⟩
  have hu01 : u0 ∈ jensen τ₁ := hSub u0 hu0H
  refine ⟨hy1, n, φ, xs, fun i ↦ ⟨(hxs i).1, hxs1 i⟩, u0, hu01, ?_⟩
  exact (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ₁) hA (unifDelta0A.{u} φ)
    (fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hu01
      | cast j =>
        cases j using Fin.lastCases with
        | last => simpa using hy1
        | cast k => simpa using hxs1 k)).mpr hev0

/-- Restricting an `IsSigma1SubA ρ A H` to an intermediate `jensen τ` containing `H`. -/
theorem isSigma1SubA_of_subset_jensen {τ ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hle : τ ≤ ρ) (hH : IsSigma1SubA ρ A H) (hSub : ∀ x ∈ H, x ∈ jensen τ) :
    IsSigma1SubA τ (A ∩ {z : ZFSet.{u} | z ∈ jensen τ}) H := by
  have hA : ∀ x ∈ jensen τ, x ∈ A ∩ {z : ZFSet.{u} | z ∈ jensen τ} ↔ x ∈ A :=
    fun x hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
  refine ⟨hSub, fun n φ xs hxs ⟨z, hzτ, hφ⟩ ↦ ?_⟩
  have hφA : φ.Eval A (Fin.snoc xs z) :=
    (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ) hA φ fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using hzτ
      | cast j => simpa using hSub _ (hxs j)).mp hφ
  obtain ⟨z0, hz0H, hφ0⟩ := hH.2 n φ xs hxs ⟨z, jensen_subset_of_le hle hzτ, hφA⟩
  exact ⟨z0, hz0H, (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen τ) hA φ fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa using hSub _ hz0H
    | cast j => simpa using hSub _ (hxs j)).mpr hφ0⟩

/-- Generic closure of an `IsSigma1SubA` substructure under a uniquely determined `IsD0` relation
whose witness lives in `jensen ρ`. -/
theorem mem_of_isSigma1SubA_isD0_unique {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hH : IsSigma1SubA ρ A H) {n : ℕ} {R : (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 1) R) {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ H)
    {y : ZFSet.{u}} (hyJ : y ∈ jensen ρ) (hRy : R (Fin.snoc xs y))
    (hUniq : ∀ y' ∈ jensen ρ, R (Fin.snoc xs y') → y' = y) : y ∈ H := by
  obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hR
  obtain ⟨y', hy'H, hφ'⟩ := hH.2 n φ xs hxs ⟨y, hyJ, (hφ A (Fin.snoc xs y)).mpr hRy⟩
  have hEq : y' = y := hUniq y' (hH.1 y' hy'H) ((hφ A (Fin.snoc xs y')).mp hφ')
  exact hEq ▸ hy'H

/-- Every finite ordinal `n.toZFSet` lies in `StrictHullA ρ A ∅` for `0 < ρ`. -/
theorem nat_toZFSet_mem_strictHullA_empty {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    ∀ n : ℕ, ((n : Ordinal.{u}).toZFSet) ∈ StrictHullA ρ A ∅ := by
  have hTV := strictHullA_tarskiVaught (A := A) (X := ∅) hρ
  intro n
  induction n with
  | zero =>
    have h0J : (∅ : ZFSet.{u}) ∈ jensen ρ := (isRudClosedSet_jensen_of_pos hρ).empty_mem
    have hmem : (∅ : ZFSet.{u}) ∈ StrictHullA ρ A ∅ :=
      mem_of_isSigma1SubA_isD0_unique hTV isD0_eq_empty (xs := Fin.elim0)
        (fun i ↦ Fin.elim0 i) h0J rfl (fun _ _ h ↦ h)
    simpa [Ordinal.toZFSet_zero] using hmem
  | succ n ih =>
    have hSuccEq : (((n + 1 : ℕ) : Ordinal.{u}).toZFSet) =
        insert ((n : Ordinal.{u}).toZFSet) ((n : Ordinal.{u}).toZFSet) := by
      rw [Nat.cast_add, Nat.cast_one, toZFSet_add_one_eq_insert]
    have hJ : insert ((n : Ordinal.{u}).toZFSet) ((n : Ordinal.{u}).toZFSet) ∈ jensen ρ :=
      (isRudClosedSet_jensen_of_pos hρ).insert_mem (hTV.1 _ ih) (hTV.1 _ ih)
    have hR : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 1 = insert (xs 0) (xs 0)) :=
      isD0_eq_insert.relabel ![1, 0, 0]
    rw [hSuccEq]
    exact mem_of_isSigma1SubA_isD0_unique hTV hR (xs := ![((n : Ordinal.{u}).toZFSet)])
      (fun i ↦ by match i with | 0 => exact ih) hJ rfl (fun _ _ h ↦ h)

/-- Every hereditarily finite set `x ∈ jensen 1` belongs to `StrictHullA ρ A ∅` for `0 < ρ`. -/
theorem jensen_one_subset_strictHullA_empty {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    ∀ x ∈ jensen (1 : Ordinal.{u}), x ∈ StrictHullA ρ A ∅ := by
  have h1le : (1 : Ordinal.{u}) ≤ ρ := Order.one_le_iff_pos.mpr hρ
  have hωle : Ordinal.omega0 ≤ Ordinal.omega0 * ρ := by
    simpa [mul_one] using mul_le_mul_right h1le Ordinal.omega0
  intro x hx
  have hxS : x ∈ sStage Ordinal.omega0 := by
    rw [← mul_one Ordinal.omega0, sStage_omega0_mul]; exact hx
  have hxH := sStage_subset_strictHullA_ords (A := A) hρ hωle x hxS
  have hSub : {z : ZFSet.{u} | ∃ ξ < Ordinal.omega0, z = ξ.toZFSet} ⊆ StrictHullA ρ A ∅ := by
    rintro z ⟨ξ, hξω, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξω
    exact nat_toZFSet_mem_strictHullA_empty hρ n
  rw [← strictHullA_idem hρ (A := A) (X := ∅)]
  exact strictHullA_mono hSub hxH

/-! ### 2. $\Delta_0$ Limit Ordinals, Ordinal Addition, and Ordinal Multiplication -/

/-- `l` is a nonzero limit ordinal as a `ZFSet`. -/
def IsLimitOrdZF (l : ZFSet.{u}) : Prop :=
  l.IsOrdinal ∧ l ≠ ∅ ∧ ∀ x ∈ l, insert x x ∈ l

@[simp] theorem not_isLimitOrdZF_empty : ¬ IsLimitOrdZF (∅ : ZFSet.{u}) :=
  fun h ↦ h.2.1 rfl

theorem isLimitOrdZF_iff {l : ZFSet.{u}} :
    IsLimitOrdZF l ↔ ∃ o : Ordinal.{u}, IsSuccLimit o ∧ l = o.toZFSet := by
  constructor
  · rintro ⟨hOrd, hne, hSucc⟩
    obtain ⟨o, rfl⟩ := exists_toZFSet_of_isOrdinal hOrd
    have hoPos : 0 < o := by
      by_contra h0
      exact hne (by rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), Ordinal.toZFSet_zero])
    refine ⟨o, Ordinal.isSuccLimit_iff.mpr ⟨hoPos.ne',
      Order.isSuccPrelimit_iff_succ_lt.mpr fun ξ hξ ↦ ?_⟩, rfl⟩
    have h1 := hSucc ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
    rw [← toZFSet_add_one_eq_insert, ← Order.succ_eq_add_one] at h1
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp h1
  · rintro ⟨o, hLim, rfl⟩
    refine ⟨isOrdinal_toZFSet o, ?_, fun x hx ↦ ?_⟩
    · intro h0
      have : (0 : Ordinal.{u}).toZFSet ∈ o.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hLim.pos
      rw [h0] at this
      exact notMem_empty _ this
    · obtain ⟨ξ, hξ, rfl⟩ := mem_toZFSet_iff.mp hx
      rw [← toZFSet_add_one_eq_insert, ← Order.succ_eq_add_one]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hLim.succ_lt hξ)

theorem isD0_isLimitOrdZF : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ IsLimitOrdZF (xs 0)) := by
  have h1 : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ ∀ x ∈ xs 0, ∃ y ∈ xs 0, y = insert x x) :=
    IsD0.bdAll 0 (IsD0.bdEx 1 (isD0_eq_insert.relabel ![0, 1, 1]))
  refine (isD0_isOrdinal.and (isD0_eq_empty.not.and h1)).congr fun xs ↦ ?_
  simp only [IsLimitOrdZF]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x ↦ imp_congr Iff.rfl ?_))
  exact ⟨fun h ↦ ⟨insert x x, h, rfl⟩, fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy⟩

/-- `l` is the least limit ordinal strictly greater than `o`. -/
def IsNextLimitOrdZF (o l : ZFSet.{u}) : Prop :=
  IsLimitOrdZF l ∧ o ∈ l ∧ ∀ y ∈ l, o ∈ y → ¬ IsLimitOrdZF y

theorem isD0_isNextLimitOrdZF :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsNextLimitOrdZF (xs 0) (xs 1)) := by
  have h1 := isD0_isLimitOrdZF.relabel (n := 2) ![1]
  have h2 := IsD0.of_mem (n := 2) 0 1
  have h3 := IsD0.bdAll (n := 2) 1
    ((IsD0.of_mem (n := 3) 1 0).imp (isD0_isLimitOrdZF.relabel (n := 3) ![0]).not)
  exact (h1.and (h2.and h3)).congr fun _ ↦ Iff.rfl

theorem isNextLimitOrdZF_unique {o l₁ l₂ : ZFSet.{u}}
    (h1 : IsNextLimitOrdZF o l₁) (h2 : IsNextLimitOrdZF o l₂) : l₁ = l₂ := by
  obtain ⟨a₁, _, rfl⟩ := isLimitOrdZF_iff.mp h1.1
  obtain ⟨a₂, _, rfl⟩ := isLimitOrdZF_iff.mp h2.1
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact False.elim (h2.2.2 a₁.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) h1.2.1 h1.1)
  · rfl
  · exact False.elim (h1.2.2 a₂.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) h2.2.1 h2.1)

theorem isNextLimitOrdZF_omega0_mul_succ {γ ν : Ordinal.{u}}
    (hlo : Ordinal.omega0 * γ ≤ ν) (hhi : ν < Ordinal.omega0 * (γ + 1)) :
    IsNextLimitOrdZF ν.toZFSet (Ordinal.omega0 * (γ + 1)).toZFSet := by
  refine ⟨isLimitOrdZF_iff.mpr ⟨Ordinal.omega0 * (γ + 1),
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (pos_add_one γ), rfl⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr hhi, fun y hy hνy hLimY ↦ ?_⟩
  obtain ⟨μ, hμLim, rfl⟩ := isLimitOrdZF_iff.mp hLimY
  have hμlt : μ < Ordinal.omega0 * γ + Ordinal.omega0 := by
    simpa [mul_add, mul_one] using Ordinal.toZFSet_mem_toZFSet_iff.mp hy
  have hγμ : Ordinal.omega0 * γ < μ := hlo.trans_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hνy)
  have hdiff_pos : 0 < μ - Ordinal.omega0 * γ := by
    by_contra h0
    have h1 := Ordinal.add_sub_cancel_of_le hγμ.le
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), add_zero] at h1
    exact hγμ.ne h1
  have hdiff_lt : μ - Ordinal.omega0 * γ < Ordinal.omega0 := by
    by_contra hge
    have h1 := add_le_add_right (not_lt.mp hge) (Ordinal.omega0 * γ)
    rw [Ordinal.add_sub_cancel_of_le hγμ.le] at h1
    exact hμlt.not_ge h1
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiff_lt
  cases k with
  | zero => rw [Nat.cast_zero] at hk; exact hdiff_pos.ne' hk
  | succ m =>
    have hμEq : μ = Order.succ (Ordinal.omega0 * γ + (m : Ordinal.{u})) := by
      have h1 := (Ordinal.add_sub_cancel_of_le hγμ.le).symm
      rw [hk, Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one] at h1
      exact h1
    exact (Order.not_isSuccLimit_succ _) (hμEq ▸ hμLim)

/-- `f` is the unique order-isomorphism `j ↦ a + j` from `b` onto `c \ a` (encoding `c = a + b`). -/
def IsOrdAddIso (a b c f : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ b.IsOrdinal ∧ c.IsOrdinal ∧ a ⊆ c ∧
  (∀ p ∈ f, ∃ j ∈ b, ∃ y ∈ c, p = pair j y ∧ y ∉ a) ∧
  (∀ j ∈ b, ∃ y ∈ c, pair j y ∈ f) ∧
  (∀ j ∈ b, ∀ y₁ ∈ c, ∀ y₂ ∈ c, pair j y₁ ∈ f → pair j y₂ ∈ f → y₁ = y₂) ∧
  (∀ j₁ ∈ b, ∀ j₂ ∈ b, ∀ y₁ ∈ c, ∀ y₂ ∈ c,
    pair j₁ y₁ ∈ f → pair j₂ y₂ ∈ f → j₁ ∈ j₂ → y₁ ∈ y₂) ∧
  (∀ y ∈ c, y ∉ a → ∃ j ∈ b, pair j y ∈ f)

@[simp] theorem isOrdAddIso_zero_right (a : Ordinal.{u}) :
    IsOrdAddIso a.toZFSet ∅ a.toZFSet ∅ := by
  refine ⟨isOrdinal_toZFSet a, Ordinal.toZFSet_zero ▸ isOrdinal_toZFSet 0,
    isOrdinal_toZFSet a, subset_rfl, fun _ h ↦ (notMem_empty _ h).elim,
    fun _ h ↦ (notMem_empty _ h).elim, fun _ h ↦ (notMem_empty _ h).elim,
    fun _ h ↦ (notMem_empty _ h).elim, fun _ hy hna ↦ (hna hy).elim⟩

private lemma isOrdAddIso_of_char {a b : Ordinal.{u}} {f : ZFSet.{u}}
    (hChar : ∀ p : ZFSet.{u}, p ∈ f ↔ ∃ j < b, p = pair j.toZFSet (a + j).toZFSet) :
    IsOrdAddIso a.toZFSet b.toZFSet (a + b).toZFSet f := by
  refine ⟨isOrdinal_toZFSet a, isOrdinal_toZFSet b, isOrdinal_toZFSet (a + b),
    fun x hx ↦ let ⟨ξ, hξ, hEq⟩ := mem_toZFSet_iff.mp hx;
      hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le (le_add_right_ord a b)),
    fun p hp ↦ ?_, fun j hj ↦ ?_, fun _ _ _ _ _ _ h1 h2 ↦ ?_,
    fun _ _ _ _ _ _ _ _ h1 h2 hj12 ↦ ?_, fun y hy hna ↦ ?_⟩
  · obtain ⟨j, hjb, rfl⟩ := (hChar p).mp hp
    exact ⟨j.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hjb, (a + j).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (add_lt_add_right hjb a), rfl,
      fun hmem ↦ (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem).not_ge (le_add_right_ord a j)⟩
  · obtain ⟨j₀, hj₀, rfl⟩ := mem_toZFSet_iff.mp hj
    exact ⟨(a + j₀).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (add_lt_add_right hj₀ a),
      (hChar _).mpr ⟨j₀, hj₀, rfl⟩⟩
  · obtain ⟨j₁, _, h1eq⟩ := (hChar _).mp h1
    obtain ⟨j₂, _, h2eq⟩ := (hChar _).mp h2
    have hj12 : j₁ = j₂ := Ordinal.toZFSet_injective
      ((pair_inj.mp h1eq).1.symm.trans (pair_inj.mp h2eq).1)
    rw [(pair_inj.mp h1eq).2, (pair_inj.mp h2eq).2, hj12]
  · obtain ⟨k₁, _, h1eq⟩ := (hChar _).mp h1
    obtain ⟨k₂, _, h2eq⟩ := (hChar _).mp h2
    rw [(pair_inj.mp h1eq).1, (pair_inj.mp h2eq).1] at hj12
    rw [(pair_inj.mp h1eq).2, (pair_inj.mp h2eq).2]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (add_lt_add_right (Ordinal.toZFSet_mem_toZFSet_iff.mp hj12) a)
  · obtain ⟨y₀, hy₀, rfl⟩ := mem_toZFSet_iff.mp hy
    have hay₀ : a ≤ y₀ := by
      by_contra hlt; exact hna (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt))
    have hjlt : y₀ - a < b := by
      by_contra hge
      have h1 := add_le_add_right (not_lt.mp hge) a
      rw [Ordinal.add_sub_cancel_of_le hay₀] at h1; exact hy₀.not_ge h1
    refine ⟨(y₀ - a).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hjlt,
      (hChar _).mpr ⟨y₀ - a, hjlt, ?_⟩⟩
    rw [Ordinal.add_sub_cancel_of_le hay₀]

theorem isD0_isOrdAddIso :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsOrdAddIso (xs 0) (xs 1) (xs 2) (xs 3)) := by
  have hP1 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ p ∈ xs 3, ∃ j ∈ xs 1, ∃ y ∈ xs 2, p = pair j y ∧ y ∉ xs 0) :=
    IsD0.bdAll 3 (IsD0.bdEx 2 (IsD0.bdEx 4
      ((isD0_eq_pair.relabel ![2, 1, 0]).and (IsD0.of_mem 0 3).not)))
  have hP2 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ ∀ j ∈ xs 1, ∃ y ∈ xs 2, pair j y ∈ xs 3) :=
    IsD0.bdAll 1 (IsD0.bdEx 3 (isD0_pair_mem.relabel ![1, 0, 5]))
  have hP3 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ j ∈ xs 1, ∀ y₁ ∈ xs 2, ∀ y₂ ∈ xs 2,
        pair j y₁ ∈ xs 3 → pair j y₂ ∈ xs 3 → y₁ = y₂) :=
    IsD0.bdAll 1 (IsD0.bdAll 3 (IsD0.bdAll 4
      ((isD0_pair_mem.relabel ![2, 1, 6]).imp
        ((isD0_pair_mem.relabel ![2, 0, 6]).imp (IsD0.of_eq 1 0)))))
  have hP4 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ j₁ ∈ xs 1, ∀ j₂ ∈ xs 1, ∀ y₁ ∈ xs 2, ∀ y₂ ∈ xs 2,
        pair j₁ y₁ ∈ xs 3 → pair j₂ y₂ ∈ xs 3 → j₁ ∈ j₂ → y₁ ∈ y₂) :=
    IsD0.bdAll 1 (IsD0.bdAll 2 (IsD0.bdAll 4 (IsD0.bdAll 5
      ((isD0_pair_mem.relabel ![3, 1, 7]).imp
        ((isD0_pair_mem.relabel ![2, 0, 7]).imp
          ((IsD0.of_mem 3 2).imp (IsD0.of_mem 1 0)))))))
  have hP5 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ y ∈ xs 2, y ∉ xs 0 → ∃ j ∈ xs 1, pair j y ∈ xs 3) :=
    IsD0.bdAll 2 ((IsD0.of_mem 0 1).not.imp
      (IsD0.bdEx 2 (isD0_pair_mem.relabel ![0, 1, 5])))
  exact ((isD0_isOrdinal.relabel ![0]).and ((isD0_isOrdinal.relabel ![1]).and
    ((isD0_isOrdinal.relabel ![2]).and ((isD0_subset.relabel ![0, 2]).and
    (hP1.and (hP2.and (hP3.and (hP4.and hP5)))))))).congr fun _ ↦ Iff.rfl

theorem ordAddIso_unique {a b : Ordinal.{u}} {c f : ZFSet.{u}}
    (h : IsOrdAddIso a.toZFSet b.toZFSet c f) :
    c = (a + b).toZFSet ∧
      ∀ p : ZFSet.{u}, p ∈ f ↔ ∃ j < b, p = pair j.toZFSet (a + j).toZFSet := by
  obtain ⟨_, _, hOrdC, hSubAC, hDom, hTot, hUniq, hMono, hSurj⟩ := h
  obtain ⟨γ, rfl⟩ := exists_toZFSet_of_isOrdinal hOrdC
  have haγ : a ≤ γ := by
    by_contra hlt
    have h1 : γ.toZFSet ∈ a.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt)
    exact (Ordinal.toZFSet_mem_toZFSet_iff.mp (hSubAC h1)).ne rfl
  have hVal : ∀ j : Ordinal.{u}, j < b →
      ∀ y < γ, pair j.toZFSet y.toZFSet ∈ f → y = a + j := by
    intro j
    refine WellFoundedLT.induction (motive := fun j ↦ j < b →
      ∀ y < γ, pair j.toZFSet y.toZFSet ∈ f → y = a + j) j fun j ih hj y hy hpair ↦ ?_
    have hyMem : y.toZFSet ∈ γ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hy
    have haj : a ≤ y := by
      obtain ⟨_, _, y', _, hEq, hna⟩ := hDom _ hpair
      rw [← (pair_inj.mp hEq).2] at hna
      by_contra hlt; exact hna (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt))
    have hle1 : a + j ≤ y := by
      by_contra hlt
      have hylt : y < a + j := lt_of_not_ge hlt
      have hj'lt : y - a < j := by
        by_contra hge
        have h1 := add_le_add_right (not_lt.mp hge) a
        rw [Ordinal.add_sub_cancel_of_le haj] at h1; exact hylt.not_ge h1
      obtain ⟨y', hy'c, hpair'⟩ := hTot (y - a).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hj'lt.trans hj))
      obtain ⟨o', ho'γ, rfl⟩ := mem_toZFSet_iff.mp hy'c
      have ho'Eq := ih (y - a) hj'lt (hj'lt.trans hj) o' ho'γ hpair'
      rw [Ordinal.add_sub_cancel_of_le haj] at ho'Eq
      have hlt' := hMono (y - a).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hj'lt.trans hj))
        j.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj) o'.toZFSet hy'c y.toZFSet hyMem
        hpair' hpair (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj'lt)
      rw [ho'Eq] at hlt'; exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt').ne rfl
    have hle2 : y ≤ a + j := by
      by_contra hlt
      have hajlt : a + j < y := lt_of_not_ge hlt
      have hna : (a + j).toZFSet ∉ a.toZFSet := fun hmem ↦
        (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem).not_ge (le_add_right_ord a j)
      obtain ⟨j'z, hj'b, hpair'⟩ := hSurj (a + j).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy)) hna
      obtain ⟨j', hj'ltb, rfl⟩ := mem_toZFSet_iff.mp hj'b
      rcases lt_trichotomy j' j with hlt' | hj'eq | hgt'
      · exact (add_lt_add_right hlt' a).ne (ih j' hlt' hj'ltb (a + j) (hajlt.trans hy) hpair').symm
      · subst j'
        exact hajlt.ne (Ordinal.toZFSet_injective (hUniq j.toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj) (a + j).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy)) y.toZFSet hyMem hpair' hpair))
      · have hlt' := hMono j.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
          j'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj'ltb) y.toZFSet hyMem
          (a + j).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy))
          hpair hpair' (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt')
        exact (hajlt.trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt')).ne rfl
    exact le_antisymm hle2 hle1
  have hγEq : γ = a + b := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have habγ : a + b < γ := lt_of_not_ge hlt
      have hna : (a + b).toZFSet ∉ a.toZFSet := fun hmem ↦
        (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem).not_ge (le_add_right_ord a b)
      obtain ⟨jz, hjb, hpair⟩ := hSurj (a + b).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr habγ) hna
      obtain ⟨j, hjb', rfl⟩ := mem_toZFSet_iff.mp hjb
      exact (add_lt_add_right hjb' a).ne (hVal j hjb' (a + b) habγ hpair).symm
    · by_contra hlt
      have hγab : γ < a + b := lt_of_not_ge hlt
      have hjlt : γ - a < b := by
        by_contra hge
        have h1 := add_le_add_right (not_lt.mp hge) a
        rw [Ordinal.add_sub_cancel_of_le haγ] at h1; exact hγab.not_ge h1
      obtain ⟨yz, hyc, hpair⟩ := hTot (γ - a).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hjlt)
      obtain ⟨y, hyγ, rfl⟩ := mem_toZFSet_iff.mp hyc
      have hyEq := hVal (γ - a) hjlt y hyγ hpair
      rw [Ordinal.add_sub_cancel_of_le haγ] at hyEq; exact hyγ.ne hyEq
  subst hγEq
  refine ⟨rfl, fun p ↦ ⟨fun hp ↦ ?_, ?_⟩⟩
  · obtain ⟨jz, hjb, yz, hyc, rfl, _⟩ := hDom p hp
    obtain ⟨j, hjb', rfl⟩ := mem_toZFSet_iff.mp hjb
    obtain ⟨y, hyc', rfl⟩ := mem_toZFSet_iff.mp hyc
    exact ⟨j, hjb', by rw [hVal j hjb' y hyc' hp]⟩
  · rintro ⟨j, hjb, rfl⟩
    obtain ⟨yz, hyc, hpair⟩ := hTot j.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hjb)
    obtain ⟨y, hyc', rfl⟩ := mem_toZFSet_iff.mp hyc
    rwa [hVal j hjb y hyc' hpair] at hpair

/-- Existence of the ordinal-addition isomorphism inside `jensen (a + b + 2)`. -/
theorem exists_ordAddIso_mem_jensen (a b : Ordinal.{u}) :
    ∃ f ∈ jensen (a + b + 2), IsOrdAddIso a.toZFSet b.toZFSet (a + b).toZFSet f := by
  refine Ordinal.limitRecOn b ?_ ?_ ?_
  · have h1 : (1 : Ordinal.{u}) ≤ a + 0 + 2 :=
      Order.one_le_iff_pos.mpr (by rw [add_zero]; exact pos_add_two a)
    refine ⟨∅, jensen_subset_of_le h1 (isRudClosedSet_jensen_of_pos one_pos).empty_mem, ?_⟩
    simp [Ordinal.toZFSet_zero]
  · intro b ih
    obtain ⟨f, hfJ, hfIso⟩ := ih
    have hPos : 0 < a + b + 2 := pos_add_two (a + b)
    have hlt_ab : a + b < Ordinal.omega0 * (a + b + 2) :=
      (lt_add_two (a + b)).trans_le (le_omega0_mul (a + b + 2))
    have hf'J : insert (pair b.toZFSet (a + b).toZFSet) f ∈ jensen (a + b + 2) :=
      (isRudClosedSet_jensen_of_pos hPos).insert_mem
        ((isRudClosedSet_jensen_of_pos hPos).pair_mem
          (toZFSet_mem_jensen_iff.mpr ((le_add_left_ord a b).trans_lt hlt_ab))
          (toZFSet_mem_jensen_iff.mpr hlt_ab)) hfJ
    have hLe : a + b + 2 ≤ a + Order.succ b + 2 :=
      add_le_add_left (add_le_add_right (Order.le_succ b) a) 2
    refine ⟨insert (pair b.toZFSet (a + b).toZFSet) f, jensen_subset_of_le hLe hf'J,
      isOrdAddIso_of_char fun p ↦ ?_⟩
    rw [mem_insert_iff, (ordAddIso_unique hfIso).2]
    constructor
    · rintro (rfl | ⟨j, hjb, rfl⟩)
      · exact ⟨b, Order.lt_succ b, rfl⟩
      · exact ⟨j, hjb.trans (Order.lt_succ b), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hj) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
  · intro b hbLim ih
    let τ : Ordinal.{u} := a + b + 1
    have hτPos : 0 < τ := pos_add_one (a + b)
    have hrcτ := isRudClosedSet_jensen_of_pos hτPos
    have habτ : a + b < Ordinal.omega0 * τ :=
      (Order.succ_eq_add_one (a + b) ▸ Order.lt_succ (a + b)).trans_le (le_omega0_mul τ)
    have haτ : a.toZFSet ∈ jensen τ :=
      toZFSet_mem_jensen_iff.mpr ((le_add_right_ord a b).trans_lt habτ)
    have hbτ : b.toZFSet ∈ jensen τ :=
      toZFSet_mem_jensen_iff.mpr ((le_add_left_ord a b).trans_lt habτ)
    have hStepD0 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
        ∃ b' ∈ xs 1, ∃ c' ∈ xs 3, ∃ g ∈ xs 3,
          IsOrdAddIso (xs 0) b' c' g ∧ xs 2 ∈ g) :=
      IsD0.bdEx 1 (IsD0.bdEx 4 (IsD0.bdEx 5
        ((isD0_isOrdAddIso.relabel ![3, 2, 1, 0]).and (IsD0.of_mem 5 0))))
    obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hStepD0
    let f : ZFSet.{u} := (jensen τ).sep (fun p ↦
      ∃ z ∈ jensen τ, φ.Eval ∅ (Fin.snoc (Fin.snoc ![a.toZFSet, b.toZFSet] p) z))
    have hfMem : f ∈ jensen (a + b + 2) := by
      have hEq : a + b + 2 = τ + 1 := by
        simp only [τ, add_assoc]; congr 1; rw [one_add_one_eq_two]
      rw [hEq]
      exact sep_sigma1A_reductTower_mem_jensen_succ hτPos 0 (Or.inl rfl) φ
        ![a.toZFSet, b.toZFSet] (fun i ↦ by match i with | 0 => exact haτ | 1 => exact hbτ)
    refine ⟨f, hfMem, isOrdAddIso_of_char fun p ↦ ?_⟩
    simp only [f, mem_sep, hφ]
    constructor
    · rintro ⟨_, z, _, b'z, hb'z, c'z, _, gz, _, hIso', hpg⟩
      obtain ⟨b', hb'lt, rfl⟩ := mem_toZFSet_iff.mp hb'z
      obtain ⟨j, hjb', rfl⟩ := ((ordAddIso_unique hIso').2 p).mp hpg
      exact ⟨j, hjb'.trans hb'lt, rfl⟩
    · rintro ⟨j, hjb, rfl⟩
      have hj1lt : Order.succ j < b := hbLim.succ_lt hjb
      obtain ⟨g, hgJ, hgIso⟩ := ih (Order.succ j) hj1lt
      have hj2lt : Order.succ j + 2 < b := by
        rw [add_two_eq_succ_succ]; exact hbLim.succ_lt (hbLim.succ_lt hj1lt)
      have hglt : a + Order.succ j + 2 ≤ τ := by
        have h1 : a + Order.succ j + 2 < a + b := by rw [add_assoc]; exact add_lt_add_right hj2lt a
        exact h1.le.trans (le_add_right_ord (a + b) 1)
      have hgτ : g ∈ jensen τ := jensen_subset_of_le hglt hgJ
      have hc'τ : (a + Order.succ j).toZFSet ∈ jensen τ :=
        toZFSet_mem_jensen_iff.mpr ((add_lt_add_right hj1lt a).trans habτ)
      have hpτ : pair j.toZFSet (a + j).toZFSet ∈ jensen τ :=
        hrcτ.pair_mem
          (toZFSet_mem_jensen_iff.mpr ((hjb.le.trans (le_add_left_ord a b)).trans_lt habτ))
          (toZFSet_mem_jensen_iff.mpr ((add_lt_add_right hjb a).trans habτ))
      refine ⟨hpτ, {(a + Order.succ j).toZFSet, g},
        hrcτ.insert_mem hc'τ (hrcτ.singleton_mem hgτ),
        (Order.succ j).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj1lt,
        (a + Order.succ j).toZFSet, by simp, g, by simp, hgIso,
        ((ordAddIso_unique hgIso).2 _).mpr ⟨j, Order.lt_succ j, rfl⟩⟩

private theorem isD0_eq_pair_pair :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ xs 0 = pair (pair (xs 1) (xs 2)) (xs 3)) := by
  have h1 := IsD0.bdEx_eq_pair (n := 4) 0 <| (IsD0.of_eq 1 5).and (isD0_eq_pair.relabel ![0, 3, 4])
  refine h1.congr fun xs ↦ ⟨fun h ↦ ⟨pair (xs 1) (xs 2), xs 3, h, rfl, rfl⟩,
    fun ⟨q, y, h0, hy, hq⟩ ↦ ?_⟩
  change y = xs 3 at hy
  change q = pair (xs 1) (xs 2) at hq
  rw [h0, hq, hy]

private theorem isD0_pair_pair_mem :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ pair (pair (xs 0) (xs 1)) (xs 2) ∈ xs 3) := by
  have h1 := IsD0.bdEx (n := 4) 3 (isD0_eq_pair_pair.relabel ![0, 1, 2, 3])
  exact h1.congr fun xs ↦ ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨p, hp, hEq⟩ ↦ hEq ▸ hp⟩

/-- `g` is the unique order-isomorphism `(i, j) ↦ a * j + i` from `(a × b, colex)` onto `c`
(encoding `c = a * b`). -/
def IsOrdMulIso (a b c g : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ b.IsOrdinal ∧ c.IsOrdinal ∧
  (∀ p ∈ g, ∃ i ∈ a, ∃ j ∈ b, ∃ y ∈ c, p = pair (pair i j) y) ∧
  (∀ i ∈ a, ∀ j ∈ b, ∃ y ∈ c, pair (pair i j) y ∈ g) ∧
  (∀ i ∈ a, ∀ j ∈ b, ∀ y₁ ∈ c, ∀ y₂ ∈ c,
    pair (pair i j) y₁ ∈ g → pair (pair i j) y₂ ∈ g → y₁ = y₂) ∧
  (∀ i₁ ∈ a, ∀ j₁ ∈ b, ∀ i₂ ∈ a, ∀ j₂ ∈ b, ∀ y₁ ∈ c, ∀ y₂ ∈ c,
    pair (pair i₁ j₁) y₁ ∈ g → pair (pair i₂ j₂) y₂ ∈ g →
    (j₁ ∈ j₂ ∨ (j₁ = j₂ ∧ i₁ ∈ i₂)) → y₁ ∈ y₂) ∧
  (∀ y ∈ c, ∃ i ∈ a, ∃ j ∈ b, pair (pair i j) y ∈ g)

@[simp] theorem isOrdMulIso_zero_right (a : Ordinal.{u}) :
    IsOrdMulIso a.toZFSet ∅ ∅ ∅ := by
  refine ⟨isOrdinal_toZFSet a, Ordinal.toZFSet_zero ▸ isOrdinal_toZFSet 0,
    Ordinal.toZFSet_zero ▸ isOrdinal_toZFSet 0,
    fun _ h ↦ (notMem_empty _ h).elim, fun _ _ _ h ↦ (notMem_empty _ h).elim,
    fun _ _ _ h ↦ (notMem_empty _ h).elim, fun _ _ _ h ↦ (notMem_empty _ h).elim,
    fun _ h ↦ (notMem_empty _ h).elim⟩

private lemma isOrdMulIso_of_char {a b : Ordinal.{u}} (haPos : 0 < a) {g : ZFSet.{u}}
    (hChar : ∀ p : ZFSet.{u}, p ∈ g ↔
      ∃ i < a, ∃ j < b, p = pair (pair i.toZFSet j.toZFSet) (a * j + i).toZFSet) :
    IsOrdMulIso a.toZFSet b.toZFSet (a * b).toZFSet g := by
  refine ⟨isOrdinal_toZFSet a, isOrdinal_toZFSet b, isOrdinal_toZFSet (a * b),
    fun p hp ↦ ?_, fun i hi j hj ↦ ?_, fun _ _ _ _ _ _ _ _ h1 h2 ↦ ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hlt ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := (hChar p).mp hp
    exact ⟨i.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,
      j.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
      (a * j + i).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_mul_of_lt_succ_right hi hj), rfl⟩
  · obtain ⟨i₀, hi₀, rfl⟩ := mem_toZFSet_iff.mp hi
    obtain ⟨j₀, hj₀, rfl⟩ := mem_toZFSet_iff.mp hj
    exact ⟨(a * j₀ + i₀).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_mul_of_lt_succ_right hi₀ hj₀),
      (hChar _).mpr ⟨i₀, hi₀, j₀, hj₀, rfl⟩⟩
  · obtain ⟨i₁, _, j₁, _, h1eq⟩ := (hChar _).mp h1
    obtain ⟨i₂, _, j₂, _, h2eq⟩ := (hChar _).mp h2
    have hp12 := (pair_inj.mp h1eq).1.symm.trans (pair_inj.mp h2eq).1
    have hi12 : i₁ = i₂ := Ordinal.toZFSet_injective (pair_inj.mp hp12).1
    have hj12 : j₁ = j₂ := Ordinal.toZFSet_injective (pair_inj.mp hp12).2
    rw [(pair_inj.mp h1eq).2, (pair_inj.mp h2eq).2, hi12, hj12]
  · obtain ⟨k₁, hk₁, l₁, _, h1eq⟩ := (hChar _).mp h1
    obtain ⟨k₂, _, l₂, _, h2eq⟩ := (hChar _).mp h2
    have h1L := pair_inj.mp (pair_inj.mp h1eq).1
    have h2L := pair_inj.mp (pair_inj.mp h2eq).1
    rw [h1L.1, h1L.2, h2L.1, h2L.2] at hlt
    rw [(pair_inj.mp h1eq).2, (pair_inj.mp h2eq).2]
    rcases hlt with hjlt | ⟨hjeq, hilt⟩
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((lt_mul_of_lt_succ_right hk₁ (Ordinal.toZFSet_mem_toZFSet_iff.mp hjlt)).trans_le
          (le_add_right_ord (a * l₂) k₂))
    · rw [Ordinal.toZFSet_injective hjeq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (add_lt_add_right (Ordinal.toZFSet_mem_toZFSet_iff.mp hilt) (a * l₂))
  · obtain ⟨y₀, hy₀, rfl⟩ := mem_toZFSet_iff.mp hy
    let j₀ := y₀ / a; let i₀ := y₀ % a
    have hi₀a : i₀ < a := Ordinal.mod_lt y₀ haPos.ne'
    have hdiv : a * j₀ + i₀ = y₀ := Ordinal.div_add_mod y₀ a
    have hj₀lt : j₀ < b := by
      by_contra hge
      have h1 : a * b ≤ a * j₀ := mul_le_mul_right (not_lt.mp hge) a
      exact hy₀.not_ge (h1.trans (hdiv ▸ le_add_right_ord (a * j₀) i₀))
    refine ⟨i₀.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hi₀a,
      j₀.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj₀lt,
      (hChar _).mpr ⟨i₀, hi₀a, j₀, hj₀lt, ?_⟩⟩
    rw [hdiv]

theorem isD0_isOrdMulIso :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsOrdMulIso (xs 0) (xs 1) (xs 2) (xs 3)) := by
  have hP1 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ p ∈ xs 3, ∃ i ∈ xs 0, ∃ j ∈ xs 1, ∃ y ∈ xs 2, p = pair (pair i j) y) :=
    IsD0.bdAll 3 (IsD0.bdEx 1 (IsD0.bdEx 3 (IsD0.bdEx 5 (isD0_eq_pair_pair.relabel ![3, 2, 1, 0]))))
  have hP2 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ i ∈ xs 0, ∀ j ∈ xs 1, ∃ y ∈ xs 2, pair (pair i j) y ∈ xs 3) :=
    IsD0.bdAll 0 (IsD0.bdAll 2 (IsD0.bdEx 4 (isD0_pair_pair_mem.relabel ![2, 1, 0, 6])))
  have hP3 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ i ∈ xs 0, ∀ j ∈ xs 1, ∀ y₁ ∈ xs 2, ∀ y₂ ∈ xs 2,
        pair (pair i j) y₁ ∈ xs 3 → pair (pair i j) y₂ ∈ xs 3 → y₁ = y₂) :=
    IsD0.bdAll 0 (IsD0.bdAll 2 (IsD0.bdAll 4 (IsD0.bdAll 5
      ((isD0_pair_pair_mem.relabel ![3, 2, 1, 7]).imp
        ((isD0_pair_pair_mem.relabel ![3, 2, 0, 7]).imp (IsD0.of_eq 1 0))))))
  have hP4 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ i₁ ∈ xs 0, ∀ j₁ ∈ xs 1, ∀ i₂ ∈ xs 0, ∀ j₂ ∈ xs 1, ∀ y₁ ∈ xs 2, ∀ y₂ ∈ xs 2,
        pair (pair i₁ j₁) y₁ ∈ xs 3 → pair (pair i₂ j₂) y₂ ∈ xs 3 →
        (j₁ ∈ j₂ ∨ (j₁ = j₂ ∧ i₁ ∈ i₂)) → y₁ ∈ y₂) :=
    IsD0.bdAll 0 (IsD0.bdAll 2 (IsD0.bdAll 2 (IsD0.bdAll 4 (IsD0.bdAll 6 (IsD0.bdAll 7
      ((isD0_pair_pair_mem.relabel ![5, 4, 1, 9]).imp
        ((isD0_pair_pair_mem.relabel ![3, 2, 0, 9]).imp
          (((IsD0.of_mem 4 2).or ((IsD0.of_eq 4 2).and (IsD0.of_mem 5 3))).imp
            (IsD0.of_mem 1 0)))))))))
  have hP5 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      ∀ y ∈ xs 2, ∃ i ∈ xs 0, ∃ j ∈ xs 1, pair (pair i j) y ∈ xs 3) :=
    IsD0.bdAll 2 (IsD0.bdEx 1 (IsD0.bdEx 3 (isD0_pair_pair_mem.relabel ![1, 0, 2, 6])))
  exact ((isD0_isOrdinal.relabel ![0]).and ((isD0_isOrdinal.relabel ![1]).and
    ((isD0_isOrdinal.relabel ![2]).and
    (hP1.and (hP2.and (hP3.and (hP4.and hP5))))))).congr fun _ ↦ Iff.rfl

theorem ordMulIso_unique {a b : Ordinal.{u}} {c g : ZFSet.{u}}
    (h : IsOrdMulIso a.toZFSet b.toZFSet c g) :
    c = (a * b).toZFSet ∧
      ∀ p : ZFSet.{u}, p ∈ g ↔
        ∃ i < a, ∃ j < b, p = pair (pair i.toZFSet j.toZFSet) (a * j + i).toZFSet := by
  obtain ⟨_, _, hOrdC, hDom, hTot, hUniq, hMono, hSurj⟩ := h
  obtain ⟨γ, rfl⟩ := exists_toZFSet_of_isOrdinal hOrdC
  have hVal : ∀ j : Ordinal.{u}, j < b → ∀ i : Ordinal.{u}, i < a →
      ∀ y < γ, pair (pair i.toZFSet j.toZFSet) y.toZFSet ∈ g → y = a * j + i := by
    intro j
    refine WellFoundedLT.induction (motive := fun j ↦ j < b → ∀ i < a,
      ∀ y < γ, pair (pair i.toZFSet j.toZFSet) y.toZFSet ∈ g → y = a * j + i) j fun j ihJ hj i ↦ ?_
    refine WellFoundedLT.induction (motive := fun i ↦ i < a →
      ∀ y < γ, pair (pair i.toZFSet j.toZFSet) y.toZFSet ∈ g → y = a * j + i) i
      fun i ihI hi y hy hpair ↦ ?_
    have hiMem : i.toZFSet ∈ a.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
    have hjMem : j.toZFSet ∈ b.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
    have hyMem : y.toZFSet ∈ γ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hy
    have hle1 : a * j + i ≤ y := by
      by_contra hlt
      have hylt : y < a * j + i := lt_of_not_ge hlt
      by_cases hge : a * j ≤ y
      · have hi'lt : y - a * j < i := by
          by_contra hge'
          have h1 := add_le_add_right (not_lt.mp hge') (a * j)
          rw [Ordinal.add_sub_cancel_of_le hge] at h1; exact hylt.not_ge h1
        obtain ⟨y'z, hy'c, hpair'⟩ := hTot (y - a * j).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hi'lt.trans hi)) j.toZFSet hjMem
        obtain ⟨y', hy'γ, rfl⟩ := mem_toZFSet_iff.mp hy'c
        have hy'Eq := ihI (y - a * j) hi'lt (hi'lt.trans hi) y' hy'γ hpair'
        rw [Ordinal.add_sub_cancel_of_le hge] at hy'Eq
        have hlt' := hMono (y - a * j).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hi'lt.trans hi)) j.toZFSet hjMem
          i.toZFSet hiMem j.toZFSet hjMem y'.toZFSet hy'c y.toZFSet hyMem hpair' hpair
          (Or.inr ⟨rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hi'lt⟩)
        rw [hy'Eq] at hlt'; exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt').ne rfl
      · have hyaj : y < a * j := lt_of_not_ge hge
        have haPos : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hyaj; exact not_lt_zero hyaj
        let j' := y / a; let i' := y % a
        have hi'a : i' < a := Ordinal.mod_lt y haPos
        have hdiv : a * j' + i' = y := Ordinal.div_add_mod y a
        have hj'lt : j' < j := by
          by_contra hge'
          have h1 : a * j ≤ a * j' := mul_le_mul_right (not_lt.mp hge') a
          exact hyaj.not_ge (h1.trans (hdiv ▸ le_add_right_ord (a * j') i'))
        obtain ⟨y'z, hy'c, hpair'⟩ := hTot i'.toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi'a)
          j'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hj'lt.trans hj))
        obtain ⟨y', hy'γ, rfl⟩ := mem_toZFSet_iff.mp hy'c
        have hy'Eq := ihJ j' hj'lt (hj'lt.trans hj) i' hi'a y' hy'γ hpair'
        rw [hdiv] at hy'Eq
        have hlt' := hMono i'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi'a)
          j'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hj'lt.trans hj))
          i.toZFSet hiMem j.toZFSet hjMem y'.toZFSet hy'c y.toZFSet hyMem hpair' hpair
          (Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj'lt))
        rw [hy'Eq] at hlt'; exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt').ne rfl
    have hle2 : y ≤ a * j + i := by
      by_contra hlt
      have hajlt : a * j + i < y := lt_of_not_ge hlt
      obtain ⟨i'z, hi'a, j'z, hj'b, hpair'⟩ := hSurj (a * j + i).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy))
      obtain ⟨i', hi'lt, rfl⟩ := mem_toZFSet_iff.mp hi'a
      obtain ⟨j', hj'lt, rfl⟩ := mem_toZFSet_iff.mp hj'b
      rcases lt_trichotomy j' j with hltJ | hj'eq | hgtJ
      · exact ((lt_mul_of_lt_succ_right hi'lt hltJ).trans_le (le_add_right_ord (a * j) i)).ne
          (ihJ j' hltJ hj'lt i' hi'lt (a * j + i) (hajlt.trans hy) hpair').symm
      · subst j'
        rcases lt_trichotomy i' i with hltI | hi'eq | hgtI
        · exact (add_lt_add_right hltI (a * j)).ne
            (ihI i' hltI hi'lt (a * j + i) (hajlt.trans hy) hpair').symm
        · subst i'
          exact hajlt.ne (Ordinal.toZFSet_injective (hUniq i.toZFSet hiMem j.toZFSet hjMem
            (a * j + i).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy))
            y.toZFSet hyMem hpair' hpair))
        · have hlt' := hMono i.toZFSet hiMem j.toZFSet hjMem
            i'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi'lt) j.toZFSet hjMem
            y.toZFSet hyMem (a * j + i).toZFSet
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy))
            hpair hpair' (Or.inr ⟨rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgtI⟩)
          exact (hajlt.trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt')).ne rfl
      · have hlt' := hMono i.toZFSet hiMem j.toZFSet hjMem
          i'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi'lt)
          j'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj'lt)
          y.toZFSet hyMem (a * j + i).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hajlt.trans hy))
          hpair hpair' (Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgtJ))
        exact (hajlt.trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt')).ne rfl
    exact le_antisymm hle2 hle1
  have hγEq : γ = a * b := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have habγ : a * b < γ := lt_of_not_ge hlt
      obtain ⟨iz, hia, jz, hjb, hpair⟩ := hSurj (a * b).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr habγ)
      obtain ⟨i, hilt, rfl⟩ := mem_toZFSet_iff.mp hia
      obtain ⟨j, hjlt, rfl⟩ := mem_toZFSet_iff.mp hjb
      exact (lt_mul_of_lt_succ_right hilt hjlt).ne (hVal j hjlt i hilt (a * b) habγ hpair).symm
    · by_contra hlt
      have hγab : γ < a * b := lt_of_not_ge hlt
      have haPos : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hγab; exact not_lt_zero hγab
      let j := γ / a; let i := γ % a
      have hia : i < a := Ordinal.mod_lt γ haPos
      have hdiv : a * j + i = γ := Ordinal.div_add_mod γ a
      have hjb : j < b := by
        by_contra hge
        have h1 : a * b ≤ a * j := mul_le_mul_right (not_lt.mp hge) a
        exact hγab.not_ge (h1.trans (hdiv ▸ le_add_right_ord (a * j) i))
      obtain ⟨yz, hyc, hpair⟩ := hTot i.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hia)
        j.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hjb)
      obtain ⟨y, hyγ, rfl⟩ := mem_toZFSet_iff.mp hyc
      have hyEq := hVal j hjb i hia y hyγ hpair
      rw [hdiv] at hyEq; exact hyγ.ne hyEq
  subst hγEq
  refine ⟨rfl, fun p ↦ ⟨fun hp ↦ ?_, ?_⟩⟩
  · obtain ⟨iz, hia, jz, hjb, yz, hyc, rfl⟩ := hDom p hp
    obtain ⟨i, hilt, rfl⟩ := mem_toZFSet_iff.mp hia
    obtain ⟨j, hjlt, rfl⟩ := mem_toZFSet_iff.mp hjb
    obtain ⟨y, hylt, rfl⟩ := mem_toZFSet_iff.mp hyc
    exact ⟨i, hilt, j, hjlt, by rw [hVal j hjlt i hilt y hylt hp]⟩
  · rintro ⟨i, hilt, j, hjlt, rfl⟩
    obtain ⟨yz, hyc, hpair⟩ := hTot i.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hilt)
      j.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hjlt)
    obtain ⟨y, hylt, rfl⟩ := mem_toZFSet_iff.mp hyc
    rwa [hVal j hjlt i hilt y hylt hpair] at hpair

/-- Existence of the ordinal-multiplication isomorphism inside `jensen (a * b + 2)`. -/
theorem exists_ordMulIso_mem_jensen (a b : Ordinal.{u}) :
    ∃ g ∈ jensen (a * b + 2), IsOrdMulIso a.toZFSet b.toZFSet (a * b).toZFSet g := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : (1 : Ordinal.{u}) ≤ 0 * b + 2 :=
      Order.one_le_iff_pos.mpr (by rw [zero_mul]; exact pos_add_two 0)
    refine ⟨∅, jensen_subset_of_le h1 (isRudClosedSet_jensen_of_pos one_pos).empty_mem, ?_⟩
    simp only [zero_mul, Ordinal.toZFSet_zero]
    refine ⟨Ordinal.toZFSet_zero ▸ isOrdinal_toZFSet 0, isOrdinal_toZFSet b,
      Ordinal.toZFSet_zero ▸ isOrdinal_toZFSet 0,
      fun _ h ↦ (notMem_empty _ h).elim, fun _ h ↦ (notMem_empty _ h).elim,
      fun _ h ↦ (notMem_empty _ h).elim, fun _ h ↦ (notMem_empty _ h).elim,
      fun _ h ↦ (notMem_empty _ h).elim⟩
  have haPos : 0 < a := pos_iff_ne_zero.mpr ha0
  have ha1 : (1 : Ordinal.{u}) ≤ a := Order.one_le_iff_pos.mpr haPos
  refine Ordinal.limitRecOn b ?_ ?_ ?_
  · have h1 : (1 : Ordinal.{u}) ≤ a * 0 + 2 :=
      Order.one_le_iff_pos.mpr (by rw [mul_zero]; exact pos_add_two 0)
    refine ⟨∅, jensen_subset_of_le h1 (isRudClosedSet_jensen_of_pos one_pos).empty_mem, ?_⟩
    simp [mul_zero, Ordinal.toZFSet_zero]
  · intro b ih
    obtain ⟨g, hgJ, hgIso⟩ := ih
    let c := a * Order.succ b
    have hcEq : c = a * b + a := by simp only [c, Order.succ_eq_add_one, mul_add, mul_one]
    have hPos : 0 < c + 2 := pos_add_two c
    have hrc := isRudClosedSet_jensen_of_pos hPos
    obtain ⟨h, hhJ, hhIso⟩ := exists_ordAddIso_mem_jensen (a * b) a
    rw [← hcEq] at hhJ hhIso
    have hgJ' : g ∈ jensen (c + 2) := jensen_subset_of_le
      (add_le_add_left (mul_le_mul_right (Order.le_succ b) a) 2) hgJ
    have hcLt : c < Ordinal.omega0 * (c + 2) := (lt_add_two c).trans_le (le_omega0_mul (c + 2))
    have haJ : a.toZFSet ∈ jensen (c + 2) := toZFSet_mem_jensen_iff.mpr
      (((by rw [hcEq]; exact le_add_left_ord (a * b) a : a ≤ c)).trans_lt hcLt)
    have hbJ : b.toZFSet ∈ jensen (c + 2) := toZFSet_mem_jensen_iff.mpr
      ((((by simpa [one_mul] using mul_le_mul_left ha1 b : b ≤ a * b)).trans
        (by rw [hcEq]; exact le_add_right_ord (a * b) a)).trans_lt hcLt)
    have hcJ : c.toZFSet ∈ jensen (c + 2) := toZFSet_mem_jensen_iff.mpr hcLt
    let U : ZFSet.{u} := (a.toZFSet.prod {b.toZFSet}).prod c.toZFSet
    have hUJ : U ∈ jensen (c + 2) :=
      hrc.prod_mem (hrc.prod_mem haJ (hrc.singleton_mem hbJ)) hcJ
    have hD0Slice : IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦
        ∃ i ∈ xs 0, ∃ y ∈ xs 2, xs 4 = pair (pair i (xs 1)) y ∧ pair i y ∈ xs 3) :=
      IsD0.bdEx 0 (IsD0.bdEx 3 ((isD0_eq_pair_pair.relabel ![6, 1, 3, 0]).and
        (isD0_pair_mem.relabel ![1, 0, 5])))
    obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hD0Slice
    let slice : ZFSet.{u} := U.sep (fun p ↦
      φ.Eval ∅ (Fin.snoc ![a.toZFSet, b.toZFSet, c.toZFSet, h] p))
    have hSliceJ : slice ∈ jensen (c + 2) :=
      sep_delta0A_mem_jensen hPos (isAmenable_empty (c + 2)) φ hUJ
        (fun i ↦ by
          match i with | 0 => exact haJ | 1 => exact hbJ | 2 => exact hcJ | 3 => exact hhJ)
    have hgChar := (ordMulIso_unique hgIso).2
    have hhChar := (ordAddIso_unique hhIso).2
    refine ⟨g ∪ slice, hrc.union_mem hgJ' hSliceJ, isOrdMulIso_of_char haPos fun p ↦ ?_⟩
    simp only [mem_union, hgChar, slice, mem_sep, hφ]
    have hSnoc : ∀ q : ZFSet.{u},
        (Fin.snoc ![a.toZFSet, b.toZFSet, c.toZFSet, h] q : Fin 5 → ZFSet.{u}) 0 = a.toZFSet ∧
        (Fin.snoc ![a.toZFSet, b.toZFSet, c.toZFSet, h] q : Fin 5 → ZFSet.{u}) 1 = b.toZFSet ∧
        (Fin.snoc ![a.toZFSet, b.toZFSet, c.toZFSet, h] q : Fin 5 → ZFSet.{u}) 2 = c.toZFSet ∧
        (Fin.snoc ![a.toZFSet, b.toZFSet, c.toZFSet, h] q : Fin 5 → ZFSet.{u}) 3 = h ∧
        (Fin.snoc ![a.toZFSet, b.toZFSet, c.toZFSet, h] q : Fin 5 → ZFSet.{u}) 4 = q :=
      fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨_, iz, hia, yz, _, hpEq, hmem⟩)
      · exact ⟨i, hi, j, hj.trans (Order.lt_succ b), rfl⟩
      · obtain ⟨h0, h1, _, h3, h4⟩ := hSnoc p
        rw [h0] at hia; rw [h1, h4] at hpEq; rw [h3] at hmem
        obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp hia
        obtain ⟨j₀, _, hEq⟩ := (hhChar _).mp hmem
        have hij : i = j₀ := Ordinal.toZFSet_injective (pair_inj.mp hEq).1
        have hyEq : yz = (a * b + i).toZFSet := hij ▸ (pair_inj.mp hEq).2
        exact ⟨i, hi, b, Order.lt_succ b, hpEq.trans (by rw [hyEq])⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hj) with hjb | hlt
      · right; subst j
        have hylt : a * b + i < c := by rw [hcEq]; exact add_lt_add_right hi (a * b)
        obtain ⟨h0, h1, h2, h3, h4⟩ := hSnoc (pair (pair i.toZFSet b.toZFSet) (a * b + i).toZFSet)
        refine ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,
            mem_singleton.mpr rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hylt⟩,
          i.toZFSet, h0.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,
          (a * b + i).toZFSet, h2.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hylt,
          by rw [h4, h1], h3.symm ▸ (hhChar _).mpr ⟨i, hi, rfl⟩⟩
      · exact Or.inl ⟨i, hi, j, hlt, rfl⟩
  · intro b hbLim ih
    let τ : Ordinal.{u} := a * b + 1
    have hτPos : 0 < τ := pos_add_one (a * b)
    have hrcτ := isRudClosedSet_jensen_of_pos hτPos
    have hb1 : (1 : Ordinal.{u}) ≤ b := Order.one_le_iff_pos.mpr hbLim.pos
    have habτ : a * b < Ordinal.omega0 * τ :=
      (Order.succ_eq_add_one (a * b) ▸ Order.lt_succ (a * b)).trans_le (le_omega0_mul τ)
    have haτ : a.toZFSet ∈ jensen τ := toZFSet_mem_jensen_iff.mpr
      (((by simpa [mul_one] using mul_le_mul_right hb1 a : a ≤ a * b)).trans_lt habτ)
    have hbτ : b.toZFSet ∈ jensen τ := toZFSet_mem_jensen_iff.mpr
      (((by simpa [one_mul] using mul_le_mul_left ha1 b : b ≤ a * b)).trans_lt habτ)
    have hStepD0 : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
        ∃ b' ∈ xs 1, ∃ c' ∈ xs 3, ∃ g ∈ xs 3,
          IsOrdMulIso (xs 0) b' c' g ∧ xs 2 ∈ g) :=
      IsD0.bdEx 1 (IsD0.bdEx 4 (IsD0.bdEx 5
        ((isD0_isOrdMulIso.relabel ![3, 2, 1, 0]).and (IsD0.of_mem 5 0))))
    obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hStepD0
    let g : ZFSet.{u} := (jensen τ).sep (fun p ↦
      ∃ z ∈ jensen τ, φ.Eval ∅ (Fin.snoc (Fin.snoc ![a.toZFSet, b.toZFSet] p) z))
    have hgMem : g ∈ jensen (a * b + 2) := by
      have hEq : a * b + 2 = τ + 1 := by
        simp only [τ, add_assoc]; congr 1; rw [one_add_one_eq_two]
      rw [hEq]
      exact sep_sigma1A_reductTower_mem_jensen_succ hτPos 0 (Or.inl rfl) φ
        ![a.toZFSet, b.toZFSet] (fun i ↦ by match i with | 0 => exact haτ | 1 => exact hbτ)
    refine ⟨g, hgMem, isOrdMulIso_of_char haPos fun p ↦ ?_⟩
    simp only [g, mem_sep, hφ]
    constructor
    · rintro ⟨_, z, _, b'z, hb'z, c'z, _, gz, _, hIso', hpg⟩
      obtain ⟨b', hb'lt, rfl⟩ := mem_toZFSet_iff.mp hb'z
      obtain ⟨i, hi, j, hjb', rfl⟩ := ((ordMulIso_unique hIso').2 p).mp hpg
      exact ⟨i, hi, j, hjb'.trans hb'lt, rfl⟩
    · rintro ⟨i, hi, j, hjb, rfl⟩
      have hj1lt : Order.succ j < b := hbLim.succ_lt hjb
      obtain ⟨g0, hg0J, hg0Iso⟩ := ih (Order.succ j) hj1lt
      have hj2lt : Order.succ j + 2 < b := by
        rw [add_two_eq_succ_succ]; exact hbLim.succ_lt (hbLim.succ_lt hj1lt)
      have hglt : a * Order.succ j + 2 ≤ τ := by
        have h2a : (2 : Ordinal.{u}) ≤ a * 2 := by
          simpa [one_mul] using mul_le_mul_left ha1 (2 : Ordinal.{u})
        have h1 : a * Order.succ j + 2 ≤ a * (Order.succ j + 2) := by
          rw [mul_add]; exact add_le_add_right h2a (a * Order.succ j)
        exact (h1.trans_lt (mul_lt_mul_of_pos_left hj2lt haPos)).le.trans
          (le_add_right_ord (a * b) 1)
      have hg0τ : g0 ∈ jensen τ := jensen_subset_of_le hglt hg0J
      have hc'τ : (a * Order.succ j).toZFSet ∈ jensen τ :=
        toZFSet_mem_jensen_iff.mpr ((mul_lt_mul_of_pos_left hj1lt haPos).trans habτ)
      have hpτ : pair (pair i.toZFSet j.toZFSet) (a * j + i).toZFSet ∈ jensen τ :=
        hrcτ.pair_mem (hrcτ.pair_mem
          ((isTransitive_jensen τ).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi) haτ)
          ((isTransitive_jensen τ).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hjb) hbτ))
          (toZFSet_mem_jensen_iff.mpr ((lt_mul_of_lt_succ_right hi hjb).trans habτ))
      refine ⟨hpτ, {(a * Order.succ j).toZFSet, g0},
        hrcτ.insert_mem hc'τ (hrcτ.singleton_mem hg0τ),
        (Order.succ j).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj1lt,
        (a * Order.succ j).toZFSet, by simp, g0, by simp, hg0Iso,
        ((ordMulIso_unique hg0Iso).2 _).mpr ⟨i, hi, j, Order.lt_succ j, rfl⟩⟩

/-- Any `IsSigma1SubA ρ A H` containing `a, b` with `a * b + 2 ≤ ρ` also contains
`(a * b).toZFSet`. -/
theorem ordMul_mem_of_isSigma1SubA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hH : IsSigma1SubA ρ A H) {a b : Ordinal.{u}}
    (haH : a.toZFSet ∈ H) (hbH : b.toZFSet ∈ H) (hle : a * b + 2 ≤ ρ) :
    (a * b).toZFSet ∈ H := by
  have hρ : 0 < ρ := (pos_add_two (a * b)).trans_le hle
  obtain ⟨g, hgJ, hgIso⟩ := exists_ordMulIso_mem_jensen a b
  have hgρ : g ∈ jensen ρ := jensen_subset_of_le hle hgJ
  have habρ : (a * b).toZFSet ∈ jensen ρ := toZFSet_mem_jensen_iff.mpr
    (((lt_add_two (a * b)).trans_le hle).trans_le (le_omega0_mul ρ))
  have hD0 : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
      ∃ c g', xs 2 = pair c g' ∧ IsOrdMulIso (xs 0) (xs 1) c g') :=
    (IsD0.bdEx_eq_pair 2 (isD0_isOrdMulIso.relabel ![2, 3, 0, 1])).congr fun _ ↦ Iff.rfl
  obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hD0
  obtain ⟨w, hwH, hφw⟩ := hH.2 2 φ ![a.toZFSet, b.toZFSet]
    (fun i ↦ by match i with | 0 => exact haH | 1 => exact hbH)
    ⟨pair (a * b).toZFSet g, (isRudClosedSet_jensen_of_pos hρ).pair_mem habρ hgρ,
      (hφ A _).mpr ⟨(a * b).toZFSet, g, rfl, hgIso⟩⟩
  obtain ⟨c, g', hwEq, hIso'⟩ := (hφ A _).mp hφw
  change w = pair c g' at hwEq
  have hcEq : c = (a * b).toZFSet := (ordMulIso_unique hIso').1
  exact mem_of_isSigma1SubA_isD0_unique hH isD0_fst_of_pair (xs := ![w])
    (fun i ↦ by match i with | 0 => exact hwH) habρ
    ⟨g', by change w = pair (a * b).toZFSet g'; rw [hwEq, hcEq]⟩
    (fun y' _ ⟨b', hEq⟩ ↦ by
      change w = pair y' b' at hEq; rw [hwEq, hcEq] at hEq; exact (pair_inj.mp hEq).1.symm)

/-- If `IsMultIndec α`, `α ≤ ρ`, `IsSigma1SubA ρ A H`, `ω < η ≤ α`, and `H ∩ α = η`, then
`IsMultIndec η`. -/
theorem isMultIndec_of_ord_closed {α ρ η : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hM : IsMultIndec α) (hαρ : α ≤ ρ) (hH : IsSigma1SubA ρ A H)
    (hωη : Ordinal.omega0 < η) (hηα : η ≤ α)
    (hIn : ∀ x < η, x.toZFSet ∈ H) (hOut : ∀ o < α, o.toZFSet ∈ H → o < η) :
    IsMultIndec η := by
  refine ⟨hωη, fun a b ha hb ↦ ?_⟩
  have habα : a * b < α := hM.2 (ha.trans_le hηα) (hb.trans_le hηα)
  have hab2 : a * b + 2 < α := by
    rw [add_two_eq_succ_succ]; exact hM.isSuccLimit.succ_lt (hM.isSuccLimit.succ_lt habα)
  exact hOut (a * b) habα (ordMul_mem_of_isSigma1SubA hH (hIn a ha) (hIn b hb) (hab2.le.trans hαρ))

/-- If `IsSigma1SubA ρ A H` and `o.toZFSet ∈ H`, then `sStage o ∈ H`. -/
theorem sStage_mem_of_isSigma1SubA {ρ o : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hH : IsSigma1SubA ρ A H) (hoH : o.toZFSet ∈ H) : sStage o ∈ H := by
  have hoρ : o < Ordinal.omega0 * ρ := toZFSet_mem_jensen_iff.mp (hH.1 _ hoH)
  have hρ : 0 < ρ := by
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), mul_zero] at hoρ; exact not_lt_zero hoρ
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have hD0 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
      ∃ F S R, xs 1 = pair F (pair S R) ∧
        ∃ o' : Ordinal.{u},
          xs 0 = o'.toZFSet ∧ F = sOrdSeq o' ∧ S = sStage o' ∧ R = sOrder o') := by
    have h1 := IsD0.bdEx_eq_pair (n := 2) 1 <| IsD0.bdEx_eq_pair 1 <|
      isD0_isStagePair.relabel ![4, 2, 0, 1]
    refine h1.congr fun xs ↦ ⟨fun ⟨F, S, R, hEq, hSt⟩ ↦
        ⟨F, pair S R, hEq, S, R, rfl, isStagePair_iff.mpr hSt⟩,
      fun ⟨F, P, hEq, S, R, hP, hSt⟩ ↦ ?_⟩
    change P = pair S R at hP
    exact ⟨F, S, R, by rw [hEq, hP], isStagePair_iff.mp hSt⟩
  obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hD0
  have hwJ : pair (sOrdSeq o) (pair (sStage o) (sOrder o)) ∈ jensen ρ :=
    hrc.pair_mem (sOrdSeq_mem_jensen hoρ)
      (hrc.pair_mem (sStage_sOrder_mem_jensen hoρ).1 (sStage_sOrder_mem_jensen hoρ).2)
  obtain ⟨w, hwH, hφw⟩ := hH.2 1 φ ![o.toZFSet] (fun i ↦ by match i with | 0 => exact hoH)
    ⟨_, hwJ, (hφ A _).mpr ⟨sOrdSeq o, sStage o, sOrder o, rfl, o, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨F, S, R, hwEq, o', ho', rfl, rfl, rfl⟩ := (hφ A _).mp hφw
  change w = pair (sOrdSeq o') (pair (sStage o') (sOrder o')) at hwEq
  have : o = o' := Ordinal.toZFSet_injective ho'
  subst this
  exact mem_of_isSigma1SubA_isD0_unique hH isD0_snd_fst_of_pair (xs := ![w])
    (fun i ↦ by match i with | 0 => exact hwH) (sStage_sOrder_mem_jensen hoρ).1
    ⟨sOrdSeq o, sOrder o, hwEq⟩
    (fun y' _ ⟨F', R', hEq⟩ ↦ by
      change w = pair F' (pair y' R') at hEq
      rw [hwEq] at hEq; exact (pair_inj.mp (pair_inj.mp hEq).2).1.symm)

/-! ### 3. Bounded Hull Supremum `hullSupOrd` -/

/-- Least ordinal `σ` such that `H ⊆ jensen σ`. -/
noncomputable def hullSupOrd (H : Set ZFSet.{u}) : Ordinal.{u} :=
  sInf {σ : Ordinal.{u} | ∀ x ∈ H, x ∈ jensen σ}

@[simp] theorem hullSupOrd_empty : hullSupOrd (∅ : Set ZFSet.{u}) = 0 :=
  le_antisymm (csInf_le' fun _ h ↦ h.elim) (zero_le : (0 : Ordinal.{u}) ≤ _)

theorem subset_jensen_hullSupOrd {H : Set ZFSet.{u}}
    (hBdd : ∃ σ : Ordinal.{u}, ∀ x ∈ H, x ∈ jensen σ) :
    ∀ x ∈ H, x ∈ jensen (hullSupOrd H) :=
  csInf_mem (s := {σ : Ordinal.{u} | ∀ x ∈ H, x ∈ jensen σ}) hBdd

theorem hullSupOrd_le {H : Set ZFSet.{u}} {σ : Ordinal.{u}}
    (h : ∀ x ∈ H, x ∈ jensen σ) : hullSupOrd H ≤ σ :=
  csInf_le' h

theorem hullSupOrd_mono {H₁ H₂ : Set ZFSet.{u}} (hSub : H₁ ⊆ H₂)
    (hBdd : ∃ σ : Ordinal.{u}, ∀ x ∈ H₂, x ∈ jensen σ) :
    hullSupOrd H₁ ≤ hullSupOrd H₂ :=
  hullSupOrd_le fun x hx ↦ subset_jensen_hullSupOrd hBdd x (hSub hx)

theorem hullSupOrd_pos_of_isSigma1SubA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hH : IsSigma1SubA ρ A H) : 0 < hullSupOrd H := by
  have h0H : (∅ : ZFSet.{u}) ∈ H :=
    mem_of_isSigma1SubA_isD0_unique hH isD0_eq_empty (xs := Fin.elim0)
      (fun i ↦ Fin.elim0 i) (isRudClosedSet_jensen_of_pos hρ).empty_mem rfl (fun _ _ h ↦ h)
  by_contra h0
  have hmem := subset_jensen_hullSupOrd ⟨ρ, hH.1⟩ ∅ h0H
  rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), jensen_zero] at hmem
  exact notMem_empty _ hmem

/-- If `IsSigma1SubA ρ A H` and `γ < hullSupOrd H`, then there is an ordinal
`ν ∈ [ω * γ, ω * hullSupOrd H)` with `ν.toZFSet ∈ H`. -/
theorem exists_ord_mem_of_lt_hullSupOrd {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hH : IsSigma1SubA ρ A H) {γ : Ordinal.{u}} (hγ : γ < hullSupOrd H) :
    ∃ ν : Ordinal.{u}, Ordinal.omega0 * γ ≤ ν ∧ ν < Ordinal.omega0 * hullSupOrd H ∧
      ν.toZFSet ∈ H := by
  have hNotSub : ¬ (∀ x ∈ H, x ∈ jensen γ) := fun h ↦ hγ.not_ge (hullSupOrd_le h)
  push Not at hNotSub
  obtain ⟨x, hxH, hxNot⟩ := hNotSub
  obtain ⟨ν₀, hν₀ρ, hxν₀⟩ := exists_sStage_of_mem_jensen hρ (hH.1 x hxH)
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have hD0 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
      ∃ ν : Ordinal.{u}, xs 1 = pair ν.toZFSet (pair (sOrdSeq ν) (pair (sStage ν) (sOrder ν))) ∧
        xs 0 ∈ sStage ν) := by
    have h1 := IsD0.bdEx_eq_pair (n := 2) 1 <| IsD0.bdEx_eq_pair 1 <| IsD0.bdEx_eq_pair 1 <|
      (isD0_isStagePair.relabel ![4, 2, 0, 1]).and (IsD0.of_mem 6 0)
    refine h1.congr fun xs ↦ ⟨fun ⟨ν, hEq, hxS⟩ ↦
        ⟨ν.toZFSet, pair (sOrdSeq ν) (pair (sStage ν) (sOrder ν)), hEq,
          sOrdSeq ν, pair (sStage ν) (sOrder ν), rfl, sStage ν, sOrder ν, rfl,
          isStagePair_iff.mpr ⟨ν, rfl, rfl, rfl, rfl⟩, hxS⟩,
      fun ⟨νz, P₁, hEq, F, P₂, hP₁, S, R, hP₂, hSt, hxS⟩ ↦ ?_⟩
    change P₁ = pair F P₂ at hP₁
    change P₂ = pair S R at hP₂
    change xs 0 ∈ S at hxS
    obtain ⟨ν, rfl, rfl, rfl, rfl⟩ := isStagePair_iff.mp hSt
    exact ⟨ν, by rw [hEq, hP₁, hP₂], hxS⟩
  obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hD0
  have hw0J : pair ν₀.toZFSet (pair (sOrdSeq ν₀) (pair (sStage ν₀) (sOrder ν₀))) ∈ jensen ρ :=
    hrc.pair_mem (toZFSet_mem_jensen_iff.mpr hν₀ρ)
      (hrc.pair_mem (sOrdSeq_mem_jensen hν₀ρ)
        (hrc.pair_mem (sStage_sOrder_mem_jensen hν₀ρ).1 (sStage_sOrder_mem_jensen hν₀ρ).2))
  obtain ⟨w, hwH, hφw⟩ := hH.2 1 φ ![x] (fun i ↦ by match i with | 0 => exact hxH)
    ⟨_, hw0J, (hφ A _).mpr ⟨ν₀, rfl, hxν₀⟩⟩
  obtain ⟨ν, hwEq, hxν⟩ := (hφ A _).mp hφw
  change w = pair ν.toZFSet (pair (sOrdSeq ν) (pair (sStage ν) (sOrder ν))) at hwEq
  change x ∈ sStage ν at hxν
  have hνJ : ν.toZFSet ∈ jensen ρ := by
    have hwJ := hH.1 w hwH; rw [hwEq] at hwJ
    exact (isTransitive_jensen ρ).mem_trans (mem_singleton.mpr rfl)
      ((isTransitive_jensen ρ).mem_trans (by simp [pair]) hwJ)
  have hνH : ν.toZFSet ∈ H :=
    mem_of_isSigma1SubA_isD0_unique hH isD0_fst_of_pair (xs := ![w])
      (fun i ↦ by match i with | 0 => exact hwH) hνJ ⟨_, hwEq⟩
      (fun y' _ ⟨b, hEq⟩ ↦ by
        change w = pair y' b at hEq; rw [hwEq] at hEq; exact (pair_inj.mp hEq).1.symm)
  have hνlo : Ordinal.omega0 * γ ≤ ν := by
    by_contra hlt
    exact hxNot (sStage_omega0_mul γ ▸ sStage_subset_of_le (lt_of_not_ge hlt).le hxν)
  have hνhi : ν < Ordinal.omega0 * hullSupOrd H :=
    toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨ρ, hH.1⟩ _ hνH)
  exact ⟨ν, hνlo, hνhi, hνH⟩

/-- If `IsSigma1SubA ρ A H` and `hullSupOrd H < ρ`, then `hullSupOrd H` is a limit ordinal. -/
theorem isSuccLimit_hullSupOrd {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hH : IsSigma1SubA ρ A H) (hlt : hullSupOrd H < ρ) :
    IsSuccLimit (hullSupOrd H) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (hullSupOrd H) with h0 | ⟨γ, hγ⟩ | hLim
  · exact False.elim ((hullSupOrd_pos_of_isSigma1SubA hρ hH).ne' h0)
  · have hγlt : γ < hullSupOrd H := hγ ▸ Order.lt_succ γ
    obtain ⟨ν, hlo, hhi, hνH⟩ := exists_ord_mem_of_lt_hullSupOrd hρ hH hγlt
    rw [← hγ, Order.succ_eq_add_one] at hhi
    have hNext := isNextLimitOrdZF_omega0_mul_succ hlo hhi
    have hγ1lt : γ + 1 < ρ := by rw [← Order.succ_eq_add_one, hγ]; exact hlt
    have hLimMem : (Ordinal.omega0 * (γ + 1)).toZFSet ∈ jensen ρ :=
      toZFSet_mem_jensen_iff.mpr (mul_lt_mul_of_pos_left hγ1lt Ordinal.omega0_pos)
    have hInH : (Ordinal.omega0 * (γ + 1)).toZFSet ∈ H :=
      mem_of_isSigma1SubA_isD0_unique hH isD0_isNextLimitOrdZF (xs := ![ν.toZFSet])
        (fun i ↦ by match i with | 0 => exact hνH) hLimMem hNext
        (fun y' _ hy' ↦ isNextLimitOrdZF_unique hy' hNext)
    have hBound : Ordinal.omega0 * (γ + 1) < Ordinal.omega0 * hullSupOrd H :=
      toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨ρ, hH.1⟩ _ hInH)
    rw [← hγ, Order.succ_eq_add_one] at hBound
    exact False.elim (hBound.ne rfl)
  · exact hLim

/-- For `IsSigma1SubA ρ A H` with `hullSupOrd H < ρ`, the ordinals in `H` are cofinal in
`ω * hullSupOrd H`. -/
theorem hullSupOrd_ords_cofinal {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hH : IsSigma1SubA ρ A H) (hlt : hullSupOrd H < ρ) :
    ∀ ξ < Ordinal.omega0 * hullSupOrd H,
      ∃ o < Ordinal.omega0 * hullSupOrd H, ξ ≤ o ∧ o.toZFSet ∈ H := by
  have hLim := isSuccLimit_hullSupOrd hρ hH hlt
  intro ξ hξ
  have hmem : ξ.toZFSet ∈ jensen (hullSupOrd H) := toZFSet_mem_jensen_iff.mpr hξ
  rw [jensen_of_isSuccLimit hLim, mem_iUnion] at hmem
  obtain ⟨⟨γ, hγlt⟩, hξγ⟩ := hmem
  have hξle : ξ < Ordinal.omega0 * γ := toZFSet_mem_jensen_iff.mp hξγ
  obtain ⟨o, hlo, hhi, hoH⟩ := exists_ord_mem_of_lt_hullSupOrd hρ hH hγlt
  exact ⟨o, hhi, hξle.le.trans hlo, hoH⟩

/-- For amenable `⟨jensen ρ, A⟩` and bounded `IsSigma1SubA ρ A H` (`hullSupOrd H < ρ`), the
restricted stage `⟨jensen (hullSupOrd H), A ∩ jensen (hullSupOrd H)⟩` is amenable. -/
theorem isAmenable_inter_hullSupOrd {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) (hH : IsSigma1SubA ρ A H) (hlt : hullSupOrd H < ρ) :
    IsAmenable (hullSupOrd H) (A ∩ {z : ZFSet.{u} | z ∈ jensen (hullSupOrd H)}) := by
  let τ := hullSupOrd H
  let A' : Set ZFSet.{u} := A ∩ {z : ZFSet.{u} | z ∈ jensen τ}
  have hτPos : 0 < τ := hullSupOrd_pos_of_isSigma1SubA hρ hH
  refine isAmenable_of_cofinal_sStage_sep hτPos (fun _ h ↦ h.2) fun o ho ↦ ?_
  obtain ⟨o', ho'lt, hoo', ho'H⟩ := hullSupOrd_ords_cofinal hρ hH hlt o ho
  have hSH : sStage o' ∈ H := sStage_mem_of_isSigma1SubA hH ho'H
  let φ : Delta0A 2 :=
    (Delta0A.bdAll (1 : Fin 2) ((Delta0A.mem 2 0).and (Delta0A.pred 2))).and
      (Delta0A.bdAll (0 : Fin 2) (Delta0A.imp (Delta0A.pred 2) (Delta0A.mem 2 1)))
  have hEval : ∀ u₀ v₀ : ZFSet.{u}, φ.Eval A (Fin.snoc ![u₀] v₀) ↔ v₀ = u₀.sep (· ∈ A) := by
    intro u₀ v₀
    simp only [φ, Delta0A.eval_and, Delta0A.eval_bdAll, Delta0A.eval_mem, Delta0A.eval_pred,
      Delta0A.eval_imp]
    constructor
    · rintro ⟨h1, h2⟩; ext t; simp only [mem_sep]
      exact ⟨fun ht ↦ h1 t ht, fun ⟨htu, htA⟩ ↦ h2 t htu htA⟩
    · rintro rfl; exact ⟨fun t ht ↦ mem_sep.mp ht, fun t htu htA ↦ mem_sep.mpr ⟨htu, htA⟩⟩
  obtain ⟨v, hvH, hφv⟩ := hH.2 1 φ ![sStage o'] (fun i ↦ by match i with | 0 => exact hSH)
    ⟨(sStage o').sep (· ∈ A), hA.2 _ (hH.1 _ hSH), (hEval _ _).mpr rfl⟩
  have hvEq : v = (sStage o').sep (· ∈ A) := (hEval _ _).mp hφv
  have hSepEq : (sStage o').sep (· ∈ A') = v := by
    rw [hvEq]; ext t; simp only [mem_sep, A', Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, htA, _⟩ ↦ ⟨ht, htA⟩,
      fun ⟨ht, htA⟩ ↦ ⟨ht, htA, sStage_omega0_mul τ ▸ sStage_subset_of_le ho'lt.le ht⟩⟩
  exact ⟨o', ho'lt, hoo', hSepEq ▸ subset_jensen_hullSupOrd ⟨ρ, hH.1⟩ v hvH⟩

/-- Inside a multiplicatively indecomposable `α`, every bounded `IsSigma1SubA α A H` has
multiplicatively indecomposable `hullSupOrd H`. -/
theorem isMultIndec_hullSupOrd {α : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hM : IsMultIndec α) (hH : IsSigma1SubA α A H) (hlt : hullSupOrd H < α) :
    IsMultIndec (hullSupOrd H) := by
  let τ := hullSupOrd H
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have h0H : (0 : Ordinal.{u}).toZFSet ∈ H := by
    rw [Ordinal.toZFSet_zero]
    exact mem_of_isSigma1SubA_isD0_unique hH isD0_eq_empty (xs := Fin.elim0)
      (fun i ↦ Fin.elim0 i) (isRudClosedSet_jensen_of_pos hαPos).empty_mem rfl (fun _ _ h ↦ h)
  have hωNext : IsNextLimitOrdZF (0 : Ordinal.{u}).toZFSet Ordinal.omega0.toZFSet := by
    have h1 := isNextLimitOrdZF_omega0_mul_succ (γ := 0) (ν := 0)
      (by simp) (by simp [Ordinal.omega0_pos])
    simpa [zero_add, mul_one] using h1
  have hωH : Ordinal.omega0.toZFSet ∈ H :=
    mem_of_isSigma1SubA_isD0_unique hH isD0_isNextLimitOrdZF (xs := ![(0 : Ordinal.{u}).toZFSet])
      (fun i ↦ by match i with | 0 => exact h0H)
      (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hM.1)) hωNext
      (fun y' _ hy' ↦ isNextLimitOrdZF_unique hy' hωNext)
  have hω2lt : Ordinal.omega0 * Ordinal.omega0 + 2 < α := by
    rw [add_two_eq_succ_succ]
    exact hM.isSuccLimit.succ_lt (hM.isSuccLimit.succ_lt (hM.2 hM.1 hM.1))
  have hω2H : (Ordinal.omega0 * Ordinal.omega0).toZFSet ∈ H :=
    ordMul_mem_of_isSigma1SubA hH hωH hωH hω2lt.le
  have hωltμ : Ordinal.omega0 < Ordinal.omega0 * τ := by
    have h1 : Ordinal.omega0 * Ordinal.omega0 < Ordinal.omega0 * τ :=
      toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨α, hH.1⟩ _ hω2H)
    have h2 : Ordinal.omega0 < Ordinal.omega0 * Ordinal.omega0 := by
      have h := mul_lt_mul_of_pos_left Ordinal.one_lt_omega0 Ordinal.omega0_pos
      rw [mul_one] at h; exact h
    exact h2.trans h1
  have hμltα : Ordinal.omega0 * τ < α := by
    rw [← hM.omega0_mul_eq]
    exact mul_lt_mul_of_pos_left hlt Ordinal.omega0_pos
  have hμM : IsMultIndec (Ordinal.omega0 * τ) := by
    refine ⟨hωltμ, fun a b ha hb ↦ ?_⟩
    obtain ⟨a', ha'lt, haa', ha'H⟩ := hullSupOrd_ords_cofinal hαPos hH hlt a ha
    obtain ⟨b', hb'lt, hbb', hb'H⟩ := hullSupOrd_ords_cofinal hαPos hH hlt b hb
    have hab'2 : a' * b' + 2 < α := by
      rw [add_two_eq_succ_succ]
      exact hM.isSuccLimit.succ_lt (hM.isSuccLimit.succ_lt
        (hM.2 (ha'lt.trans hμltα) (hb'lt.trans hμltα)))
    have hmulH : (a' * b').toZFSet ∈ H :=
      ordMul_mem_of_isSigma1SubA hH ha'H hb'H hab'2.le
    have hmulLt : a' * b' < Ordinal.omega0 * τ :=
      toZFSet_mem_jensen_iff.mp (subset_jensen_hullSupOrd ⟨α, hH.1⟩ _ hmulH)
    exact (mul_le_mul' haa' hbb').trans_lt hmulLt
  have hEq : Ordinal.omega0 * τ = τ := by
    have h1 : Ordinal.omega0 * (Ordinal.omega0 * τ) = Ordinal.omega0 * τ := hμM.omega0_mul_eq
    rcases lt_trichotomy (Ordinal.omega0 * τ) τ with hlt' | heq | hgt'
    · exact False.elim ((mul_lt_mul_of_pos_left hlt' Ordinal.omega0_pos).ne h1)
    · exact heq
    · exact False.elim ((mul_lt_mul_of_pos_left hgt' Ordinal.omega0_pos).ne' h1)
  change IsMultIndec τ
  rwa [← hEq]

/-- `hullSupOrd` commutes with nonempty unions of uniformly bounded sets. -/
theorem hullSupOrd_iUnion {ι : Sort*} [Nonempty ι] {S : ι → Set ZFSet.{u}}
    (hBdd : ∃ σ : Ordinal.{u}, ∀ i x, x ∈ S i → x ∈ jensen σ) :
    hullSupOrd (⋃ i, S i) = ⨆ i, hullSupOrd (S i) := by
  obtain ⟨σ, hσ⟩ := hBdd
  have hBddU : ∃ τ : Ordinal.{u}, ∀ x ∈ ⋃ i, S i, x ∈ jensen τ :=
    ⟨σ, fun x hx ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hx; hσ i x hi⟩
  have hBddR : BddAbove (Set.range fun i ↦ hullSupOrd (S i)) :=
    ⟨σ, by rintro _ ⟨i, rfl⟩; exact hullSupOrd_le (hσ i)⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ hullSupOrd_mono (Set.subset_iUnion S i) hBddU)
  refine hullSupOrd_le fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact jensen_subset_of_le (le_ciSup hBddR i)
    (subset_jensen_hullSupOrd ⟨σ, hσ i⟩ x hi)

/-! ### 4. From $\Sigma_1$-Singularization on the Reduct Tower to `¬ IsRegularInJensen α (β + 1)` -/

/-- If `IsMultIndec α` and `IsSigma1SingA ρ A α`, then `α ≤ ρ`. -/
theorem le_of_isMultIndec_isSigma1SingA {α ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hM : IsMultIndec α) (hSing : IsSigma1SingA ρ A α) : α ≤ ρ := by
  obtain ⟨δ, q, _, _, hCof⟩ := hSing
  have hαωρ : α ≤ Ordinal.omega0 * ρ := by
    by_contra hlt
    obtain ⟨η, _, hle, hηH⟩ := hCof (Ordinal.omega0 * ρ) (lt_of_not_ge hlt)
    have hηlt : η < Ordinal.omega0 * ρ := toZFSet_mem_jensen_iff.mp hηH.1
    exact hηlt.not_ge hle
  rw [← hM.omega0_mul_eq] at hαωρ
  by_contra hlt
  exact hαωρ.not_gt (mul_lt_mul_of_pos_left (lt_of_not_ge hlt) Ordinal.omega0_pos)

/-- Any $\Sigma_1$-singularization of a multiplicatively indecomposable `α` at any reduct tower
stage `(reductTower β k)` yields a cofinal map in `jensen (β + 1)`, i.e.
`¬ IsRegularInJensen α (β + 1)`. -/
theorem exists_not_isRegularInJensen_succ_of_isSigma1SingA {α β : Ordinal.{u}}
    (hM : IsMultIndec α) (hβ : 0 < β) (k : ℕ)
    (hSing : IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α) :
    ¬ IsRegularInJensen α (β + 1) := by
  set ρk := (reductTower β k).1
  set Ak := (reductTower β k).2
  have hρkPos : 0 < ρk := reductTower_pos hβ k
  have hρkLe : ρk ≤ β := reductTower_le hβ (Nat.zero_le k)
  have hAm : IsAmenable ρk Ak := reductTower_amenable hβ k
  have hαρk : α ≤ ρk := le_of_isMultIndec_isSigma1SingA hM hSing
  obtain ⟨δ, q, hδα, hq, hCof⟩ := hSing
  let δ₁ : Ordinal.{u} := δ + 1
  have hδ₁Pos : 0 < δ₁ := pos_add_one δ
  have hδ₁α : δ₁ < α := by
    change δ + 1 < α; rw [← Order.succ_eq_add_one]; exact hM.isSuccLimit.succ_lt hδα
  have hδ₁ρk : δ₁ < ρk := hδ₁α.trans_le hαρk
  let u : ZFSet.{u} := jensen δ₁
  have huα : u ∈ jensen α := jensen_mem_of_lt hδ₁α
  have huρk : u ∈ jensen ρk := jensen_mem_of_lt hδ₁ρk
  have hqρk : ordListToTuple q ∈ jensen ρk := ordListToTuple_mem_jensen hρkPos hq
  have hrcβ := isRudClosedSet_jensen_of_pos hβ
  have hSubHull : ∀ y,
      y ∈ StrictHullA ρk Ak ({z : ZFSet.{u} | ∃ ζ < δ, z = ζ.toZFSet} ∪
        {z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet}) →
      y ∈ StrictHullA ρk Ak ({z : ZFSet.{u} | z ∈ jensen δ₁} ∪
        {z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet}) := by
    intro y hy
    refine strictHullA_mono (Set.union_subset_union_left _ ?_) hy
    rintro z ⟨ζ, hζδ, rfl⟩
    have hδlt : δ < δ₁ := by change δ < δ + 1; rw [← Order.succ_eq_add_one]; exact Order.lt_succ δ
    exact toZFSet_mem_jensen_iff.mpr ((hζδ.trans hδlt).trans_le (le_omega0_mul δ₁))
  -- Params: 0: qTup, 1..6: natZF 0..5, 7: u, 8: p (pair e y), 9: z (witness).
  let ψ : Delta0A 10 :=
    Delta0A.bdEx (8 : Fin 10) (Delta0A.bdEx (Fin.last 10)
      (Delta0A.bdEx (8 : Fin 10).castSucc.castSucc (Delta0A.bdEx (Fin.last 12)
        ((d0AEqPair.mapVars ![(8 : Fin 14), 11, 13]).and
          ((Delta0A.mem 11 7).and
            (reductDecForm.{u}.mapVars ![0, 1, 2, 3, 4, 5, 6, 11, 13, 9]))))))
  let ps : Fin 8 → ZFSet.{u} :=
    ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
      natZF.{u} 4, natZF.{u} 5, u]
  have hps : ∀ i, ps i ∈ jensen ρk := fun i ↦ by
    match i with
    | 0 => exact hqρk
    | 1 => exact natZF_mem_jensen hρkPos 0
    | 2 => exact natZF_mem_jensen hρkPos 1
    | 3 => exact natZF_mem_jensen hρkPos 2
    | 4 => exact natZF_mem_jensen hρkPos 3
    | 5 => exact natZF_mem_jensen hρkPos 4
    | 6 => exact natZF_mem_jensen hρkPos 5
    | 7 => exact huρk
  have hψ : ∀ (p z : ZFSet.{u}), ψ.Eval Ak (Fin.snoc (Fin.snoc ps p) z) ↔
      ∃ e ∈ u, ∃ y, p = pair e y ∧
        reductDecForm.{u}.Eval Ak (Fin.snoc (Fin.snoc
          ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z) := by
    intro p z
    simp only [ψ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.mapVars_eval]
    have h8 : (Fin.snoc (Fin.snoc ps p) z : Fin 10 → ZFSet.{u}) 8 = p := rfl
    have h7 : ∀ w₁ e w₂ y : ZFSet.{u},
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) z) w₁) e) w₂) y
          : Fin 14 → ZFSet.{u}) 7 = u := fun _ _ _ _ ↦ rfl
    have h11 : ∀ w₁ e w₂ y : ZFSet.{u},
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) z) w₁) e) w₂) y
          : Fin 14 → ZFSet.{u}) 11 = e := fun _ _ _ _ ↦ rfl
    constructor
    · rintro ⟨w₁, _, e, _, w₂, _, y, _, hEqP, heu, hDec⟩
      have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) z) w₁) e) w₂) y ∘
          ![(8 : Fin 14), 11, 13] = ![p, e, y] := funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
      have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) z) w₁) e) w₂) y ∘
          ![(0 : Fin 14), 1, 2, 3, 4, 5, 6, 11, 13, 9] =
          Fin.snoc (Fin.snoc ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z :=
        funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
      rw [h1, eval_d0A_eq_pair] at hEqP
      rw [h11, h7] at heu
      rw [h2] at hDec
      exact ⟨e, heu, y, hEqP, hDec⟩
    · rintro ⟨e, heu, y, rfl, hDec⟩
      refine ⟨{e}, by rw [h8]; simp [pair], e, by change e ∈ ({e} : ZFSet.{u}); simp,
        {e, y}, by change {e, y} ∈ pair e y; simp [pair],
        y, by change y ∈ ({e, y} : ZFSet.{u}); simp, ?_, ?_, ?_⟩
      · have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (pair e y)) z)
            {e}) e) {e, y}) y ∘ ![(8 : Fin 14), 11, 13] = ![pair e y, e, y] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        rw [h1, eval_d0A_eq_pair]
      · exact heu
      · have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps (pair e y)) z)
            {e}) e) {e, y}) y ∘ ![(0 : Fin 14), 1, 2, 3, 4, 5, 6, 11, 13, 9] =
            Fin.snoc (Fin.snoc ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
              natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z :=
          funext fun r ↦ by match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
        rw [h2]; exact hDec
  let f : ZFSet.{u} := (jensen β).sep (fun p ↦
    ∃ z ∈ jensen ρk, ψ.Eval Ak (Fin.snoc (Fin.snoc ps p) z))
  have hfMem : f ∈ jensen (β + 1) :=
    sep_sigma1A_reductTower_mem_jensen_succ hβ k (Or.inl rfl) ψ ps hps
  intro hReg
  refine hReg u huα f hfMem ⟨?_, ?_⟩
  · intro e _ y₁ _ y₂ _ h1 h2
    obtain ⟨_, z₁, hz₁, hψ₁⟩ := mem_sep.mp h1
    obtain ⟨_, z₂, hz₂, hψ₂⟩ := mem_sep.mp h2
    obtain ⟨e₁, _, y₁', hEq₁, hDec₁⟩ := (hψ _ z₁).mp hψ₁
    obtain ⟨e₂, _, y₂', hEq₂, hDec₂⟩ := (hψ _ z₂).mp hψ₂
    have he1 : e = e₁ := (pair_inj.mp hEq₁).1
    have hy1 : y₁ = y₁' := (pair_inj.mp hEq₁).2
    have he2 : e = e₂ := (pair_inj.mp hEq₂).1
    have hy2 : y₂ = y₂' := (pair_inj.mp hEq₂).2
    subst he1; subst hy1; subst hy2; rw [← he2] at hDec₂
    exact reductDecForm_unique hz₁ hz₂ hDec₁ hDec₂
  · intro ξ hξα
    obtain ⟨ξ₀, hξ₀α, rfl⟩ := mem_toZFSet_iff.mp hξα
    obtain ⟨η, hηα, hξ₀η, hηHull⟩ := hCof ξ₀ hξ₀α
    obtain ⟨e, heu, z, hzρk, hDec⟩ := exists_reductDecForm_of_mem_strictHullA hρkPos hAm hδ₁Pos
      hδ₁ρk.le hq (hSubHull _ hηHull)
    have hPairβ : pair e η.toZFSet ∈ jensen β :=
      hrcβ.pair_mem (jensen_subset_of_le (hδ₁ρk.le.trans hρkLe) heu)
        (jensen_subset_of_le hρkLe (toZFSet_mem_jensen_iff.mpr
          ((hηα.trans_le hαρk).trans_le (le_omega0_mul ρk))))
    refine ⟨e, heu, η.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hηα, ?_,
      mem_sep.mpr ⟨hPairβ, z, hzρk, (hψ _ _).mpr ⟨e, heu, η.toZFSet, rfl, hDec⟩⟩⟩
    rcases eq_or_lt_of_le hξ₀η with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

end ZFSet
