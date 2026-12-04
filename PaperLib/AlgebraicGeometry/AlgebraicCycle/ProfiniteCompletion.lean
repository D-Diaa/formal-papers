module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback

/-!
# Profinite Completion, Inverse-Limit Torsion-Freeness, and Prime-to-`N` Cycle Surjectivity

This module develops `ℓ`-adic profinite completions and bilinear pairing descent, Tate modules and
saturated-quotient inverse-limit torsion-freeness (with a non-saturated counterexample on
`AddCircle (1 : ℚ)`), and prime-to-`N` push-pull surjectivity specialized to finite flat algebraic
cycle pushforward.

## Main declarations
- `AddCommGroup.nsmulRangeSubgroup`, `AddCommGroup.modPowTransition`,
  `AddCommGroup.padicCompletion`, `AddCommGroup.toPadicCompletion`,
  `AddCommGroup.padicLevelProj`, `AddCommGroup.padicCompletionMap`,
  `AddCommGroup.padicCompletionEquiv`, `AddCommGroup.toPadicCompletionEquivOfExponent`,
  `AddCommGroup.descendPairingToPadicCompletion`.
- `AddCommGroup.torsionSubgroup`, `AddCommGroup.tateModule`, `AddCommGroup.tateModuleMap`,
  `AddCommGroup.nsmul_eq_zero_of_tateModule`, `AddCommGroup.coprimeNsmulEquivTorsionSubgroup`,
  `AddCommGroup.zsmul_eq_zero_iff_of_tateModule`, `AddCommGroup.saturatedQuotientLimit`,
  `AddCommGroup.nsmul_eq_zero_of_saturatedQuotientLimit`,
  `AddCommGroup.zsmul_eq_zero_iff_of_saturatedQuotientLimit`,
  `AddCommGroup.exists_nontrivial_addCircle_nonSaturated_twoTorsion`.
- `AddCommGroup.rightInverse_of_push_pull_eq_nsmul_of_coprime`,
  `AddCommGroup.surjective_of_push_pull_eq_nsmul_of_coprime`,
  `AddCommGroup.surjective_quotientMap_of_push_pull_eq_nsmul`,
  `AlgebraicGeometry.AlgebraicCycle.mapHeightHom`,
  `AlgebraicGeometry.AlgebraicCycle.surjective_modN_map_height_of_finite_flat`,
  `AddCommGroup.exists_nontrivial_push_pull_surjective_and_not_surjective`.
-/

@[expose] public section

universe u

namespace AddCommGroup

private lemma bezout_zsmul_eq_self {G : Type*} [AddCommGroup G] {u m : ℕ} (h : Nat.Coprime u m)
    {x : G} (hx : m • x = 0) : ((u : ℤ) * Nat.gcdA u m) • x = x := by
  have hbez : (u : ℤ) * Nat.gcdA u m + (m : ℤ) * Nat.gcdB u m = 1 := by
    simpa [mul_comm] using (Nat.gcd_eq_gcd_ab u m).symm.trans (congrArg Nat.cast h)
  have hm : (m : ℤ) • x = 0 := by rwa [natCast_zsmul]
  calc ((u : ℤ) * Nat.gcdA u m) • x
      = ((u : ℤ) * Nat.gcdA u m) • x + Nat.gcdB u m • ((m : ℤ) • x) := by
        rw [hm, smul_zero, add_zero]
    _ = ((u : ℤ) * Nat.gcdA u m + (m : ℤ) * Nat.gcdB u m) • x := by
        rw [add_smul, smul_smul, mul_comm (Nat.gcdB u m) (m : ℤ)]
    _ = x := by rw [hbez, one_smul]

private lemma zsmul_eq_zero_iff_of_prime_step {G : Type*} [AddCommGroup G] {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hstep : ∀ x : G, ℓ • x = 0 → x = 0)
    (hcop_kill : ∀ {u : ℕ}, Nat.Coprime u ℓ → ∀ x : G, u • x = 0 → x = 0)
    (m : ℤ) (x : G) : m • x = 0 ↔ m = 0 ∨ x = 0 := by
  refine ⟨fun hm ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right
    have hnat : m.natAbs • x = 0 := by
      simpa [natCast_zsmul] using (show (m.natAbs : ℤ) • x = 0 by
        rcases Int.natAbs_eq m with hp | hn
        · rwa [← hp]
        · rw [← neg_eq_zero, ← neg_smul, ← hn, hm])
    obtain ⟨k, u, hcop, hm_eq⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hm0) ℓ hℓ.ne_one
    have hpow : (ℓ ^ k) • x = 0 := hcop_kill (hℓ.coprime_iff_not_dvd.mpr hcop).symm ((ℓ ^ k) • x)
      (by rwa [← mul_nsmul', mul_comm, ← hm_eq])
    clear hm hm0 hnat hcop hm_eq u m
    induction k with
    | zero => simpa using hpow
    | succ k ih => exact ih (hstep _ (by rwa [← mul_nsmul', ← pow_succ']))

/-! ### 1. `ℓ`-adic profinite completion and bilinear pairing descent -/

section Basic

/-- The subgroup `m • A = {m • b | b ∈ A}` of `A`. -/
def nsmulRangeSubgroup (m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom m).range

/-- Defining equation for `AddCommGroup.nsmulRangeSubgroup`. -/
theorem nsmulRangeSubgroup_def (m : ℕ) (A : Type*) [AddCommGroup A] :
    nsmulRangeSubgroup m A = (nsmulAddMonoidHom m).range := rfl

/-- Membership in `nsmulRangeSubgroup m A` holds iff an element is an `m`-multiple in `A`. -/
@[simp, grind =] theorem mem_nsmulRangeSubgroup_iff {m : ℕ} {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ nsmulRangeSubgroup m A ↔ ∃ b : A, m • b = a := Iff.rfl

/-- Divisibility `m₁ ∣ m₂` gives inclusion `nsmulRangeSubgroup m₂ A ≤ nsmulRangeSubgroup m₁ A`. -/
theorem nsmulRangeSubgroup_mono_of_dvd {m₁ m₂ : ℕ} {A : Type*} [AddCommGroup A] (h : m₁ ∣ m₂) :
    nsmulRangeSubgroup m₂ A ≤ nsmulRangeSubgroup m₁ A := by
  rintro a ⟨b, rfl⟩; obtain ⟨k, rfl⟩ := h
  exact ⟨k • b, by change m₁ • (k • b) = (m₁ * k) • b; rw [mul_nsmul']⟩

/-- Any homomorphism `f : A →+ B` maps `nsmulRangeSubgroup m A` into `nsmulRangeSubgroup m B`. -/
theorem nsmulRangeSubgroup_le_comap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) : nsmulRangeSubgroup m A ≤ (nsmulRangeSubgroup m B).comap f := by
  rintro _ ⟨a, rfl⟩; exact ⟨f a, by simp⟩

end Basic

section PadicCompletion

variable (ℓ : ℕ) (A : Type*) [AddCommGroup A]

/-- The canonical transition homomorphism `A / ℓ^(n+1) A →+ A / ℓ^n A`. -/
def modPowTransition (n : ℕ) :
    (A ⧸ nsmulRangeSubgroup (ℓ ^ (n + 1)) A) →+ (A ⧸ nsmulRangeSubgroup (ℓ ^ n) A) :=
  QuotientAddGroup.map (nsmulRangeSubgroup (ℓ ^ (n + 1)) A) (nsmulRangeSubgroup (ℓ ^ n) A)
    (AddMonoidHom.id A) (nsmulRangeSubgroup_mono_of_dvd (pow_dvd_pow ℓ (Nat.le_succ n)))

/-- Defining equation for `AddCommGroup.modPowTransition`. -/
theorem modPowTransition_def (n : ℕ) :
    modPowTransition ℓ A n =
      QuotientAddGroup.map (nsmulRangeSubgroup (ℓ ^ (n + 1)) A) (nsmulRangeSubgroup (ℓ ^ n) A)
        (AddMonoidHom.id A) (nsmulRangeSubgroup_mono_of_dvd (pow_dvd_pow ℓ (Nat.le_succ n))) := rfl

/-- `modPowTransition` sends the coset of `a` at level `n + 1` to the coset of `a` at level `n`. -/
@[simp, grind =] theorem modPowTransition_mk (n : ℕ) (a : A) :
    modPowTransition ℓ A n (QuotientAddGroup.mk a) = QuotientAddGroup.mk a := rfl

/-- The subgroup of compatible families in `∏ n, A / ℓ^n A`. -/
def padicCompletionSubgroup : AddSubgroup (∀ n : ℕ, A ⧸ nsmulRangeSubgroup (ℓ ^ n) A) where
  carrier := {x | ∀ n : ℕ, modPowTransition ℓ A n (x (n + 1)) = x n}
  zero_mem' n := map_zero (modPowTransition ℓ A n)
  add_mem' {x y} hx hy n := by
    change modPowTransition ℓ A n (x (n + 1) + y (n + 1)) = x n + y n; rw [map_add, hx n, hy n]
  neg_mem' {x} hx n := by change modPowTransition ℓ A n (-x (n + 1)) = -x n; rw [map_neg, hx n]

/-- The `ℓ`-adic profinite completion `\varprojlim_n A / ℓ^n A` of an abelian group `A`. -/
def padicCompletion : Type _ :=
  {x : ∀ n : ℕ, A ⧸ nsmulRangeSubgroup (ℓ ^ n) A //
    ∀ n : ℕ, modPowTransition ℓ A n (x (n + 1)) = x n}

/-- Additive group structure on `padicCompletion ℓ A`. -/
instance instAddCommGroupPadicCompletion : AddCommGroup (padicCompletion ℓ A) :=
  inferInstanceAs (AddCommGroup (padicCompletionSubgroup ℓ A))

/-- Level-`n` projection `padicCompletion ℓ A →+ A ⧸ nsmulRangeSubgroup (ℓ ^ n) A`. -/
def padicLevelProj (n : ℕ) : padicCompletion ℓ A →+ A ⧸ nsmulRangeSubgroup (ℓ ^ n) A :=
  AddMonoidHom.mk' (fun x ↦ x.1 n) fun _ _ ↦ rfl

/-- Defining formula for `AddCommGroup.padicLevelProj`. -/
theorem padicLevelProj_def (n : ℕ) (x : padicCompletion ℓ A) :
    padicLevelProj ℓ A n x = x.1 n := rfl

/-- Defining compatibility relation for elements of `padicCompletion`. -/
theorem padicCompletion_def (x : padicCompletion ℓ A) (n : ℕ) :
    modPowTransition ℓ A n (padicLevelProj ℓ A (n + 1) x) = padicLevelProj ℓ A n x := x.2 n

variable {ℓ A}

/-- Evaluation of `padicLevelProj` at level `n` extracts the `n`-th coordinate. -/
@[grind =] theorem padicLevelProj_apply (x : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ A n x = x.1 n := rfl

/-- Extensionality for `padicCompletion`: elements agree iff all level projections agree. -/
@[ext] theorem padicCompletion.ext {x y : padicCompletion ℓ A}
    (h : ∀ n : ℕ, padicLevelProj ℓ A n x = padicLevelProj ℓ A n y) : x = y :=
  Subtype.ext (funext h)

/-- Level projection of `0` in `padicCompletion`. -/
@[simp, grind =] theorem padicCompletion_zero (n : ℕ) :
    padicLevelProj ℓ A n (0 : padicCompletion ℓ A) = 0 := rfl

/-- Level projection of `x + y` in `padicCompletion`. -/
@[simp, grind =] theorem padicCompletion_add (x y : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ A n (x + y) = padicLevelProj ℓ A n x + padicLevelProj ℓ A n y := rfl

/-- Level projection of `-x` in `padicCompletion`. -/
@[simp, grind =] theorem padicCompletion_neg (x : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ A n (-x) = -padicLevelProj ℓ A n x := rfl

/-- Level projection of `x - y` in `padicCompletion`. -/
@[simp, grind =] theorem padicCompletion_sub (x y : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ A n (x - y) = padicLevelProj ℓ A n x - padicLevelProj ℓ A n y := rfl

/-- Level projection of `k • x` (`k : ℕ`) in `padicCompletion`. -/
@[simp, grind =] theorem padicCompletion_nsmul (k : ℕ) (x : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ A n (k • x) = k • padicLevelProj ℓ A n x :=
  map_nsmul (padicLevelProj ℓ A n) k x

/-- Level projection of `k • x` (`k : ℤ`) in `padicCompletion`. -/
@[simp, grind =] theorem padicCompletion_zsmul (k : ℤ) (x : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ A n (k • x) = k • padicLevelProj ℓ A n x :=
  map_zsmul (padicLevelProj ℓ A n) k x

variable (ℓ A)

/-- Canonical homomorphism `A →+ padicCompletion ℓ A`. -/
def toPadicCompletion : A →+ padicCompletion ℓ A :=
  AddMonoidHom.mk' (fun a ↦ ⟨fun _ ↦ QuotientAddGroup.mk a, fun _ ↦ rfl⟩) fun _ _ ↦ by ext n; rfl

/-- Defining coordinate formula for `AddCommGroup.toPadicCompletion`. -/
theorem toPadicCompletion_def (a : A) (n : ℕ) :
    (toPadicCompletion ℓ A a).1 n = QuotientAddGroup.mk a := rfl

/-- Projecting `toPadicCompletion ℓ A a` to level `n` recovers `QuotientAddGroup.mk a`. -/
@[simp, grind =] theorem padicLevelProj_toPadicCompletion (n : ℕ) (a : A) :
    padicLevelProj ℓ A n (toPadicCompletion ℓ A a) = QuotientAddGroup.mk a := rfl

/-- Every level projection `padicLevelProj ℓ A n` is surjective onto `A / ℓ^n A`. -/
theorem padicLevelProj_surjective (n : ℕ) : Function.Surjective (padicLevelProj ℓ A n) := fun q ↦
  let ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q; ⟨toPadicCompletion ℓ A a, ha⟩

/-- Surjectivity of `padicLevelProj ℓ A n` onto `(padicLevelProj ℓ A n).range`. -/
theorem padicLevelProj_surjective_range (n : ℕ) :
    Function.Surjective (padicLevelProj ℓ A n).rangeRestrict :=
  (padicLevelProj ℓ A n).rangeRestrict_surjective

/-- Kernel of `toPadicCompletion ℓ A` is `\bigcap_n ℓ^n A`. -/
theorem ker_toPadicCompletion :
    (toPadicCompletion ℓ A).ker = ⨅ n : ℕ, nsmulRangeSubgroup (ℓ ^ n) A := by
  ext a; simp only [AddMonoidHom.mem_ker, padicCompletion.ext_iff, padicLevelProj_toPadicCompletion,
    padicCompletion_zero, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_iInf]

/-- If `∃ N : ℕ, ∀ a : A, (ℓ ^ N) • a = 0`, then `toPadicCompletion ℓ A` is an additive
isomorphism `A ≃+ padicCompletion ℓ A`. -/
noncomputable def toPadicCompletionEquivOfExponent (h : ∃ N : ℕ, ∀ a : A, (ℓ ^ N) • a = 0) :
    A ≃+ padicCompletion ℓ A :=
  AddEquiv.ofBijective (toPadicCompletion ℓ A) <| by
    obtain ⟨N, hN⟩ := h
    have hbot : nsmulRangeSubgroup (ℓ ^ N) A = ⊥ := by
      rw [eq_bot_iff]; rintro y ⟨b, rfl⟩; rw [AddSubgroup.mem_bot]; simpa using hN b
    refine ⟨(AddMonoidHom.ker_eq_bot_iff _).mp (by
      rw [ker_toPadicCompletion, eq_bot_iff]; intro a ha
      simpa [hbot] using AddSubgroup.mem_iInf.mp ha N), fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (padicLevelProj ℓ A N x)
    refine ⟨a, ?_⟩; ext n; rw [padicLevelProj_toPadicCompletion]
    have hdown : ∀ k m : ℕ, ∀ b : A, padicLevelProj ℓ A (m + k) x = QuotientAddGroup.mk b →
        padicLevelProj ℓ A m x = QuotientAddGroup.mk b := fun k ↦ by
      induction k with
      | zero => intro m b hb; simpa using hb
      | succ k ih =>
        intro m b hb; rw [← padicCompletion_def ℓ A x m,
          ih (m + 1) b (by rwa [add_right_comm, Nat.add_assoc]), modPowTransition_mk]
    rcases le_total n N with hn | hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hdown k n a ha.symm).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (padicLevelProj ℓ A (N + k) x)
      have hz : b - a = 0 := by
        simpa [hbot, sub_eq_add_neg, add_comm] using
          QuotientAddGroup.eq.mp (ha.trans (hdown k N b hb.symm))
      rw [← hb, (eq_of_sub_eq_zero hz).symm]

/-- `toPadicCompletionEquivOfExponent` agrees with `toPadicCompletion` on elements of `A`. -/
@[simp] theorem toPadicCompletionEquivOfExponent_apply
    (h : ∃ N : ℕ, ∀ a : A, (ℓ ^ N) • a = 0) (a : A) :
    toPadicCompletionEquivOfExponent ℓ A h a = toPadicCompletion ℓ A a := rfl

/-- Bilinear pairing descent: if `b : B` satisfies `(ℓ ^ k) • b = 0`, then `pair b : A →+ C`
vanishes on `nsmulRangeSubgroup (ℓ ^ k) A` and descends through `padicLevelProj ℓ A k` to
`padicCompletion ℓ A →+ C`. -/
def descendPairingToPadicCompletion {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (pair : B →+ A →+ C) {b : B} {k : ℕ} (hb : (ℓ ^ k) • b = 0) : padicCompletion ℓ A →+ C :=
  (QuotientAddGroup.lift (nsmulRangeSubgroup (ℓ ^ k) A) (pair b) (by
    rintro _ ⟨a, rfl⟩; change pair b ((ℓ ^ k) • a) = 0
    rw [map_nsmul, ← AddMonoidHom.nsmul_apply, ← map_nsmul, hb, map_zero,
      AddMonoidHom.zero_apply])).comp (padicLevelProj ℓ A k)

/-- Evaluating `descendPairingToPadicCompletion` on `toPadicCompletion ℓ A a` gives `pair b a`. -/
@[simp, grind =] theorem descendPairingToPadicCompletion_toPadicCompletion {B C : Type*}
    [AddCommGroup B] [AddCommGroup C] (pair : B →+ A →+ C) {b : B} {k : ℕ} (hb : (ℓ ^ k) • b = 0)
    (a : A) : descendPairingToPadicCompletion ℓ A pair hb (toPadicCompletion ℓ A a) = pair b a :=
  rfl

end PadicCompletion

section Functoriality

/-- Functorial map on `padicCompletion` induced by `f : A →+ B`. -/
def padicCompletionMap (ℓ : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    padicCompletion ℓ A →+ padicCompletion ℓ B :=
  AddMonoidHom.mk'
    (fun x ↦ ⟨fun n ↦ QuotientAddGroup.map (nsmulRangeSubgroup (ℓ ^ n) A)
      (nsmulRangeSubgroup (ℓ ^ n) B) f (nsmulRangeSubgroup_le_comap (ℓ ^ n) f)
      (padicLevelProj ℓ A n x), fun n ↦ by
        obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (padicLevelProj ℓ A (n + 1) x)
        have hxn : padicLevelProj ℓ A n x = QuotientAddGroup.mk q := by
          rw [← padicCompletion_def ℓ A x n, ← hq, modPowTransition_mk]
        change modPowTransition ℓ B n (QuotientAddGroup.map _ _ f _ (padicLevelProj ℓ A (n + 1) x))
          = QuotientAddGroup.map _ _ f _ (padicLevelProj ℓ A n x)
        rw [← hq, hxn]; rfl⟩)
    fun x y ↦ padicCompletion.ext fun n ↦ by
      change QuotientAddGroup.map (nsmulRangeSubgroup (ℓ ^ n) A) (nsmulRangeSubgroup (ℓ ^ n) B) f
        (nsmulRangeSubgroup_le_comap (ℓ ^ n) f) (padicLevelProj ℓ A n (x + y)) = _ + _
      rw [padicCompletion_add, map_add]

/-- Level-`n` projection of `padicCompletionMap ℓ f x`. -/
@[simp, grind =] theorem padicLevelProj_padicCompletionMap (ℓ : ℕ) {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (f : A →+ B) (x : padicCompletion ℓ A) (n : ℕ) :
    padicLevelProj ℓ B n (padicCompletionMap ℓ f x) = QuotientAddGroup.map
      (nsmulRangeSubgroup (ℓ ^ n) A) (nsmulRangeSubgroup (ℓ ^ n) B) f
      (nsmulRangeSubgroup_le_comap (ℓ ^ n) f) (padicLevelProj ℓ A n x) := rfl

/-- `padicCompletionMap` preserves identity homomorphisms. -/
@[simp] theorem padicCompletionMap_id (ℓ : ℕ) (A : Type*) [AddCommGroup A] :
    padicCompletionMap ℓ (AddMonoidHom.id A) = AddMonoidHom.id (padicCompletion ℓ A) := by
  ext x n; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (padicLevelProj ℓ A n x)
  rw [padicLevelProj_padicCompletionMap, ← ha, QuotientAddGroup.map_mk, AddMonoidHom.id_apply,
    AddMonoidHom.id_apply, ha]

/-- `padicCompletionMap` preserves composition of homomorphisms. -/
@[simp] theorem padicCompletionMap_comp (ℓ : ℕ) {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (g : B →+ C) (f : A →+ B) :
    padicCompletionMap ℓ (g.comp f) = (padicCompletionMap ℓ g).comp (padicCompletionMap ℓ f) := by
  ext x n; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (padicLevelProj ℓ A n x)
  rw [AddMonoidHom.comp_apply, padicLevelProj_padicCompletionMap, padicLevelProj_padicCompletionMap,
    padicLevelProj_padicCompletionMap, ← ha, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk,
    QuotientAddGroup.map_mk, AddMonoidHom.comp_apply]

/-- Additive equivalence of `ℓ`-adic completions induced by `e : A ≃+ B`. -/
def padicCompletionEquiv (ℓ : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : padicCompletion ℓ A ≃+ padicCompletion ℓ B :=
  AddMonoidHom.toAddEquiv (padicCompletionMap ℓ (e : A →+ B))
    (padicCompletionMap ℓ (e.symm : B →+ A))
    (by rw [← padicCompletionMap_comp,
      show (e.symm : B →+ A).comp (e : A →+ B) = .id A by ext; simp, padicCompletionMap_id])
    (by rw [← padicCompletionMap_comp,
      show (e : A →+ B).comp (e.symm : B →+ A) = .id B by ext; simp, padicCompletionMap_id])

/-- Forward evaluation of `padicCompletionEquiv`. -/
@[simp, grind =] theorem padicCompletionEquiv_apply (ℓ : ℕ) {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ B) (x : padicCompletion ℓ A) :
    padicCompletionEquiv ℓ e x = padicCompletionMap ℓ (e : A →+ B) x := rfl

/-- Inverse evaluation of `padicCompletionEquiv`. -/
@[simp, grind =] theorem padicCompletionEquiv_symm_apply (ℓ : ℕ) {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ B) (y : padicCompletion ℓ B) :
    (padicCompletionEquiv ℓ e).symm y = padicCompletionMap ℓ (e.symm : B →+ A) y := rfl

end Functoriality

/-! ### 2. Tate module, inverse-limit torsion-freeness, and saturated quotient towers -/

section TorsionSubgroup

/-- The `m`-torsion subgroup `A[m] = {a : A | m • a = 0}`. -/
def torsionSubgroup (m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | m • a = 0}
  zero_mem' := smul_zero m
  add_mem' {a b} ha hb := by change m • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change m • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- Membership in `torsionSubgroup m A` holds iff `m • a = 0`. -/
@[simp, grind =] theorem mem_torsionSubgroup_iff {m : ℕ} {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ torsionSubgroup m A ↔ m • a = 0 := Iff.rfl

/-- If `Nat.Coprime u m`, scalar multiplication `u • ·` is an additive automorphism of
`torsionSubgroup m A`. -/
def coprimeNsmulEquivTorsionSubgroup (A : Type*) [AddCommGroup A] {u m : ℕ}
    (h : Nat.Coprime u m) : torsionSubgroup m A ≃+ torsionSubgroup m A :=
  AddMonoidHom.toAddEquiv
    (AddMonoidHom.mk'
      (fun x ↦ ⟨u • x.1, by rw [mem_torsionSubgroup_iff, smul_comm, x.2, smul_zero]⟩)
      fun _ _ ↦ by ext; simp [smul_add])
    (AddMonoidHom.mk'
      (fun x ↦ ⟨Nat.gcdA u m • x.1, by
        rw [mem_torsionSubgroup_iff, ← natCast_zsmul, smul_comm, natCast_zsmul, x.2, smul_zero]⟩)
      fun _ _ ↦ by ext; simp [smul_add])
    (by
      ext x; change (Nat.gcdA u m • (u • x.1) : A) = x.1
      rw [← natCast_zsmul x.1 u, smul_smul, mul_comm]; exact bezout_zsmul_eq_self h x.2)
    (by
      ext x; change (u • (Nat.gcdA u m • x.1) : A) = x.1
      rw [← natCast_zsmul _ u, smul_smul]; exact bezout_zsmul_eq_self h x.2)

/-- Underlying value of `coprimeNsmulEquivTorsionSubgroup`. -/
@[simp, grind =] theorem coprimeNsmulEquivTorsionSubgroup_apply {A : Type*} [AddCommGroup A]
    {u m : ℕ} (h : Nat.Coprime u m) (x : torsionSubgroup m A) :
    ((coprimeNsmulEquivTorsionSubgroup A h x : torsionSubgroup m A) : A) = u • x.1 := rfl

end TorsionSubgroup

section TateModule

variable (ℓ : ℕ) (A : Type*) [AddCommGroup A]

/-- Transition map `A[ℓ^(n+1)] →+ A[ℓ^n]` given by `a ↦ ℓ • a`. -/
def tateTransition (n : ℕ) : torsionSubgroup (ℓ ^ (n + 1)) A →+ torsionSubgroup (ℓ ^ n) A :=
  AddMonoidHom.mk'
    (fun x ↦ ⟨ℓ • x.1, by rw [mem_torsionSubgroup_iff, ← mul_nsmul, ← pow_succ']; exact x.2⟩)
    fun _ _ ↦ by ext; simp [smul_add]

/-- The subgroup of compatible families in `∏ n, A[ℓ^n]`. -/
def tateModuleSubgroup : AddSubgroup (∀ n : ℕ, torsionSubgroup (ℓ ^ n) A) where
  carrier := {x | ∀ n : ℕ, ℓ • (x (n + 1)).1 = (x n).1}
  zero_mem' _ := smul_zero ℓ
  add_mem' {x y} hx hy n := by
    change ℓ • ((x (n + 1)).1 + (y (n + 1)).1) = (x n).1 + (y n).1; rw [smul_add, hx n, hy n]
  neg_mem' {x} hx n := by change ℓ • (-(x (n + 1)).1) = -(x n).1; rw [smul_neg, hx n]

/-- The `ℓ`-adic Tate module `\varprojlim_n A[ℓ^n]` of an abelian group `A`. -/
def tateModule : Type _ :=
  {x : ∀ n : ℕ, torsionSubgroup (ℓ ^ n) A // ∀ n : ℕ, ℓ • (x (n + 1)).1 = (x n).1}

/-- Additive group structure on `tateModule ℓ A`. -/
instance instAddCommGroupTateModule : AddCommGroup (tateModule ℓ A) :=
  inferInstanceAs (AddCommGroup (tateModuleSubgroup ℓ A))

/-- Defining compatibility relation for elements of `tateModule`. -/
theorem tateModule_def (x : tateModule ℓ A) (n : ℕ) : ℓ • (x.1 (n + 1)).1 = (x.1 n).1 := x.2 n

variable {ℓ A}

/-- Extensionality for `tateModule`: elements agree iff all underlying torsion coordinates agree. -/
@[ext] theorem tateModule.ext {x y : tateModule ℓ A} (h : ∀ n : ℕ, (x.1 n).1 = (y.1 n).1) : x = y :=
  Subtype.ext (funext fun n ↦ Subtype.ext (h n))

/-- Level-`n` coordinate of `0` in `tateModule`. -/
@[simp] theorem tateModule_zero_val (n : ℕ) : ((0 : tateModule ℓ A).1 n).1 = 0 := rfl

/-- Level-`n` coordinate of `x + y` in `tateModule`. -/
@[simp, grind =] theorem tateModule_add_val (x y : tateModule ℓ A) (n : ℕ) :
    ((x + y).1 n).1 = (x.1 n).1 + (y.1 n).1 := rfl

/-- Level-`n` coordinate of `-x` in `tateModule`. -/
@[simp, grind =] theorem tateModule_neg_val (x : tateModule ℓ A) (n : ℕ) :
    ((-x).1 n).1 = -(x.1 n).1 := rfl

/-- Level-`n` coordinate of `k • x` (`k : ℕ`) in `tateModule`. -/
@[simp, grind =] theorem tateModule_nsmul_val (k : ℕ) (x : tateModule ℓ A) (n : ℕ) :
    ((k • x).1 n).1 = k • (x.1 n).1 := rfl

/-- Level-`n` coordinate of `k • x` (`k : ℤ`) in `tateModule`. -/
@[simp, grind =] theorem tateModule_zsmul_val (k : ℤ) (x : tateModule ℓ A) (n : ℕ) :
    ((k • x).1 n).1 = k • (x.1 n).1 := rfl

/-- Functorial map on `tateModule` induced by `f : A →+ B`. -/
def tateModuleMap (ℓ : ℕ) {B : Type*} [AddCommGroup B] (f : A →+ B) :
    tateModule ℓ A →+ tateModule ℓ B :=
  AddMonoidHom.mk'
    (fun x ↦
      ⟨fun n ↦ ⟨f (x.1 n).1, by
        rw [mem_torsionSubgroup_iff, ← map_nsmul, mem_torsionSubgroup_iff.mp (x.1 n).2, map_zero]⟩,
       fun n ↦ by change ℓ • f (x.1 (n + 1)).1 = f (x.1 n).1; rw [← map_nsmul, x.2 n]⟩)
    fun x y ↦ tateModule.ext fun n ↦ map_add f (x.1 n).1 (y.1 n).1

/-- Level-`n` coordinate of `tateModuleMap ℓ f x`. -/
@[simp, grind =] theorem tateModuleMap_val (ℓ : ℕ) {B : Type*} [AddCommGroup B]
    (f : A →+ B) (x : tateModule ℓ A) (n : ℕ) :
    ((tateModuleMap ℓ f x).1 n).1 = f (x.1 n).1 := rfl

/-- `tateModuleMap` preserves identity homomorphisms. -/
@[simp] theorem tateModuleMap_id (ℓ : ℕ) :
    tateModuleMap ℓ (AddMonoidHom.id A) = AddMonoidHom.id (tateModule ℓ A) := by ext x n; rfl

/-- `tateModuleMap` preserves composition of homomorphisms. -/
@[simp] theorem tateModuleMap_comp (ℓ : ℕ) {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) :
    tateModuleMap ℓ (g.comp f) = (tateModuleMap ℓ g).comp (tateModuleMap ℓ f) := by ext x n; rfl

/-- Unconditional `ℓ`-torsion-freeness of `tateModule ℓ A`: `ℓ • x = 0 → x = 0`. -/
theorem nsmul_eq_zero_of_tateModule {x : tateModule ℓ A} (hx : ℓ • x = 0) : x = 0 := by
  ext n
  have h1 : ℓ • (x.1 (n + 1)).1 = 0 := by
    simpa [tateModule_nsmul_val] using congrArg (fun z : tateModule ℓ A ↦ (z.1 (n + 1)).1) hx
  rw [← x.2 n, h1]; rfl

/-- Complete `ℤ`-torsion-freeness of `tateModule ℓ A` when `Nat.Prime ℓ`:
`m • x = 0 ↔ m = 0 ∨ x = 0`. -/
theorem zsmul_eq_zero_iff_of_tateModule (hℓ : Nat.Prime ℓ) (m : ℤ) (x : tateModule ℓ A) :
    m • x = 0 ↔ m = 0 ∨ x = 0 :=
  zsmul_eq_zero_iff_of_prime_step hℓ (fun _ ↦ nsmul_eq_zero_of_tateModule)
    (fun hcop y hy ↦ by
      ext n
      have heq : coprimeNsmulEquivTorsionSubgroup A (hcop.pow_right n) (y.1 n) =
          coprimeNsmulEquivTorsionSubgroup A (hcop.pow_right n) 0 := by
        apply Subtype.ext; rw [coprimeNsmulEquivTorsionSubgroup_apply, map_zero]
        simpa [tateModule_nsmul_val] using congrArg (fun z : tateModule ℓ A ↦ (z.1 n).1) hy
      exact congrArg Subtype.val
        ((coprimeNsmulEquivTorsionSubgroup A (hcop.pow_right n)).injective heq)) m x

end TateModule

section SaturatedQuotientTower

variable (ℓ : ℕ) (A : Type*) [AddCommGroup A] (I : ℕ → AddSubgroup A)

/-- Transition map on quotient torsion groups `A[ℓ^(n+1)] / I_{n+1} →+ A[ℓ^n] / I_n`
induced by `a ↦ ℓ • a` when `ℓ • I_{n+1} ⊆ I_n`. -/
def saturatedQuotientTransition (hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n) (n : ℕ) :
    (torsionSubgroup (ℓ ^ (n + 1)) A ⧸
        (I (n + 1)).addSubgroupOf (torsionSubgroup (ℓ ^ (n + 1)) A)) →+
      (torsionSubgroup (ℓ ^ n) A ⧸ (I n).addSubgroupOf (torsionSubgroup (ℓ ^ n) A)) :=
  QuotientAddGroup.map _ _ (tateTransition ℓ A n) (fun x hx ↦ hstep n x.1 hx)

/-- The subgroup of compatible families for `saturatedQuotientLimit`. -/
def saturatedQuotientLimitSubgroup (hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n) :
    AddSubgroup (∀ n : ℕ, torsionSubgroup (ℓ ^ n) A ⧸ (I n).addSubgroupOf _) where
  carrier := {x | ∀ n : ℕ, saturatedQuotientTransition ℓ A I hstep n (x (n + 1)) = x n}
  zero_mem' n := map_zero (saturatedQuotientTransition ℓ A I hstep n)
  add_mem' {x y} hx hy n := by
    change saturatedQuotientTransition ℓ A I hstep n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' {x} hx n := by
    change saturatedQuotientTransition ℓ A I hstep n (-x (n + 1)) = -x n; rw [map_neg, hx n]

/-- The inverse limit `\varprojlim_n (A[ℓ^n] / (I_n ⊓ A[ℓ^n]))` along `a ↦ ℓ • a`. -/
def saturatedQuotientLimit (hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n) : Type _ :=
  {x : ∀ n : ℕ, torsionSubgroup (ℓ ^ n) A ⧸ (I n).addSubgroupOf (torsionSubgroup (ℓ ^ n) A) //
    ∀ n : ℕ, saturatedQuotientTransition ℓ A I hstep n (x (n + 1)) = x n}

/-- Additive group structure on `saturatedQuotientLimit`. -/
instance instAddCommGroupSaturatedQuotientLimit (hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n) :
    AddCommGroup (saturatedQuotientLimit ℓ A I hstep) :=
  inferInstanceAs (AddCommGroup (saturatedQuotientLimitSubgroup ℓ A I hstep))

/-- Extensionality for `saturatedQuotientLimit`. -/
@[ext] theorem saturatedQuotientLimit.ext {hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n}
    {x y : saturatedQuotientLimit ℓ A I hstep} (h : ∀ n : ℕ, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

/-- Level-`n` coordinate of `0` in `saturatedQuotientLimit`. -/
@[simp] theorem saturatedQuotientLimit_zero_val {hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n}
    (n : ℕ) : (0 : saturatedQuotientLimit ℓ A I hstep).1 n = 0 := rfl

/-- Level-`n` coordinate of `k • x` (`k : ℕ`) in `saturatedQuotientLimit`. -/
@[simp, grind =] theorem saturatedQuotientLimit_nsmul_val
    {hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n} (k : ℕ)
    (x : saturatedQuotientLimit ℓ A I hstep) (n : ℕ) : (k • x).1 n = k • x.1 n := rfl

/-- Level-`n` coordinate of `k • x` (`k : ℤ`) in `saturatedQuotientLimit`. -/
@[simp, grind =] theorem saturatedQuotientLimit_zsmul_val
    {hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n} (k : ℤ)
    (x : saturatedQuotientLimit ℓ A I hstep) (n : ℕ) : (k • x).1 n = k • x.1 n := rfl

/-- **Saturated quotient criterion for `ℓ`-torsion-freeness**: if `I (n + 1) ⊓ A[ℓ^n] = I n` for
all `n`, then `\varprojlim_n (A[ℓ^n] / I_n)` is `ℓ`-torsion-free. -/
theorem nsmul_eq_zero_of_saturatedQuotientLimit {hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n}
    (hsat : ∀ n : ℕ, I (n + 1) ⊓ torsionSubgroup (ℓ ^ n) A = I n)
    {x : saturatedQuotientLimit ℓ A I hstep} (hx : ℓ • x = 0) : x = 0 := by
  ext n; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.1 (n + 1))
  have h1 : ℓ • x.1 (n + 1) = 0 := by
    simpa only [saturatedQuotientLimit_nsmul_val, saturatedQuotientLimit_zero_val] using
      congrArg (fun z : saturatedQuotientLimit ℓ A I hstep ↦ z.1 (n + 1)) hx
  rw [← ha, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h1
  have ha_In : ℓ • a.1 ∈ I n := (hsat n ▸ ⟨by simpa [AddSubgroup.mem_addSubgroupOf] using h1,
    (tateTransition ℓ A n a).2⟩)
  rw [← x.2 n, ← ha]; change QuotientAddGroup.mk (tateTransition ℓ A n a) = 0
  rwa [QuotientAddGroup.eq_zero_iff]

/-- **Complete `ℤ`-torsion-freeness of saturated quotient inverse limits**: when `Nat.Prime ℓ` and
`I (n + 1) ⊓ A[ℓ^n] = I n` for all `n`, `m • x = 0 ↔ m = 0 ∨ x = 0`. -/
theorem zsmul_eq_zero_iff_of_saturatedQuotientLimit (hℓ : Nat.Prime ℓ)
    (hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), ℓ • a ∈ I n)
    (hsat : ∀ n : ℕ, I (n + 1) ⊓ torsionSubgroup (ℓ ^ n) A = I n)
    (m : ℤ) (x : saturatedQuotientLimit ℓ A I hstep) : m • x = 0 ↔ m = 0 ∨ x = 0 :=
  zsmul_eq_zero_iff_of_prime_step hℓ (fun _ ↦ nsmul_eq_zero_of_saturatedQuotientLimit ℓ A I hsat)
    (fun {u} hcop y hy ↦ by
      ext n; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (y.1 n)
      have hux : u • y.1 n = 0 := by
        simpa [saturatedQuotientLimit_nsmul_val] using
          congrArg (fun z : saturatedQuotientLimit ℓ A I hstep ↦ z.1 n) hy
      let q : torsionSubgroup (ℓ ^ n) A ⧸ (I n).addSubgroupOf _ := QuotientAddGroup.mk a
      have hq_tor : (ℓ ^ n) • q = 0 := by
        change (ℓ ^ n) • QuotientAddGroup.mk a = 0
        rw [← QuotientAddGroup.mk_nsmul, show (ℓ ^ n) • a = 0 from Subtype.ext a.2]; rfl
      have hq_u : ((u : ℤ) * Nat.gcdA u (ℓ ^ n)) • q = 0 := by
        rw [mul_comm, mul_zsmul, natCast_zsmul]
        change Nat.gcdA u (ℓ ^ n) • (u • QuotientAddGroup.mk a) = 0; rw [ha, hux, smul_zero]
      rw [← ha]; exact (bezout_zsmul_eq_self (hcop.pow_right n) hq_tor).symm.trans hq_u) m x

end SaturatedQuotientTower

private def nonSaturatedSubgroup : ℕ → AddSubgroup (AddCircle (1 : ℚ))
  | 0 => ⊥ | 1 => ⊥ | n + 2 => torsionSubgroup (2 ^ (n + 1)) (AddCircle (1 : ℚ))

private lemma nonSaturatedSubgroup_le (n : ℕ) :
    nonSaturatedSubgroup n ≤ torsionSubgroup (2 ^ n) (AddCircle (1 : ℚ)) := by
  rcases n with _ | _ | n <;> try exact bot_le
  intro a ha; rw [mem_torsionSubgroup_iff, pow_succ, mul_nsmul]
  rw [nonSaturatedSubgroup, mem_torsionSubgroup_iff] at ha; rw [ha, smul_zero]

private lemma nonSaturatedSubgroup_step (n : ℕ) (a : AddCircle (1 : ℚ))
    (ha : a ∈ nonSaturatedSubgroup (n + 1)) : 2 • a ∈ nonSaturatedSubgroup n := by
  rcases n with _ | _ | n
  · rw [nonSaturatedSubgroup, AddSubgroup.mem_bot] at ha; rw [ha, smul_zero]; exact zero_mem _
  · rwa [nonSaturatedSubgroup, mem_torsionSubgroup_iff, pow_one] at ha
  · rw [nonSaturatedSubgroup, mem_torsionSubgroup_iff] at ha ⊢; rwa [← mul_nsmul', ← pow_succ]

private lemma addCircle_half_mem_two_torsion :
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∈ torsionSubgroup (2 ^ 1) (AddCircle (1 : ℚ)) ∧
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  refine ⟨by rw [mem_torsionSubgroup_iff, pow_one, ← AddCircle.coe_nsmul]; norm_num, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff (1 / 2 : ℚ)).mp h
  have h2 : (2 : ℤ) * m = 1 := by
    exact_mod_cast (by linarith [show (m : ℚ) = 1 / 2 by simpa [zsmul_eq_mul] using hm] :
      (2 : ℚ) * m = 1)
  omega

private lemma addCircle_two_pow_div_mem (n : ℕ) :
    ((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∈
      torsionSubgroup (2 ^ (n + 1)) (AddCircle (1 : ℚ)) := by
  rw [mem_torsionSubgroup_iff, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    show ((2 ^ (n + 1) : ℕ) : ℚ) * (1 / (2 ^ (n + 1) : ℚ)) = 1 by push_cast; field_simp]
  exact AddCircle.coe_period (p := (1 : ℚ))

private lemma addCircle_two_pow_div_step (n : ℕ) :
    2 • ((1 / (2 ^ (n + 2) : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
      ((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; congr 1; rw [pow_succ']; push_cast; field_simp

private lemma addCircle_mem_nonSaturated_of_int_div {n : ℕ} {c : ℤ} :
    ((c : ℚ) / (2 ^ n : ℚ) : AddCircle (1 : ℚ)) ∈ nonSaturatedSubgroup (n + 1) := by
  have hint (k : ℤ) : ((k : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [← mul_one (k : ℚ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  cases n with
  | zero => rw [nonSaturatedSubgroup, AddSubgroup.mem_bot]; simp [hint c]
  | succ n =>
    rw [nonSaturatedSubgroup, mem_torsionSubgroup_iff, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      show ((2 ^ (n + 1) : ℕ) : ℚ) * ((c : ℚ) / (2 ^ (n + 1) : ℚ)) = c by push_cast; field_simp,
      hint]

private lemma addCircle_nonSaturated_level_dichotomy (n : ℕ)
    (a : torsionSubgroup (2 ^ (n + 1)) (AddCircle (1 : ℚ))) :
    (QuotientAddGroup.mk a : _ ⧸ (nonSaturatedSubgroup (n + 1)).addSubgroupOf _) = 0 ∨
    (QuotientAddGroup.mk a : _ ⧸ (nonSaturatedSubgroup (n + 1)).addSubgroupOf _) =
      QuotientAddGroup.mk ⟨((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)),
        addCircle_two_pow_div_mem n⟩ := by
  obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (by positivity : 0 < 2 ^ (n + 1))).mp a.2
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, ← hm,
      show ((k + k : ℕ) : ℚ) / ((2 ^ (n + 1) : ℕ) : ℚ) * (1 : ℚ) = ((k : ℤ) : ℚ) / (2 ^ n : ℚ) by
        rw [pow_succ']; push_cast; field_simp; ring]
    exact addCircle_mem_nonSaturated_of_int_div
  · right; rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    change -a.1 + ((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∈ nonSaturatedSubgroup (n + 1)
    rw [show -a.1 + ((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
        (((-k : ℤ) : ℚ) / (2 ^ n : ℚ) : AddCircle (1 : ℚ)) by
      rw [← hm, ← AddCircle.coe_neg, ← AddCircle.coe_add]
      congr 1; rw [pow_succ']; push_cast; field_simp; ring]
    exact addCircle_mem_nonSaturated_of_int_div

private lemma addCircle_two_pow_div_notMem (n : ℕ) :
    ((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∉ nonSaturatedSubgroup (n + 1) := by
  intro h; rcases n with _ | n
  · exact addCircle_half_mem_two_torsion.2 (by simpa [nonSaturatedSubgroup] using h)
  · rw [nonSaturatedSubgroup, mem_torsionSubgroup_iff, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      show ((2 ^ (n + 1) : ℕ) : ℚ) * (1 / (2 ^ (n + 2) : ℚ)) = 1 / 2 by
        rw [pow_succ']; push_cast; field_simp; ring] at h
    exact addCircle_half_mem_two_torsion.2 h

/-- **Sharpness counterexample for non-saturated quotient towers**: on `A = AddCircle (1 : ℚ)` at
`ℓ = 2`, the tower `I 0 = ⊥`, `I 1 = ⊥`, `I (n + 2) = A[2^(n+1)]` satisfies `I n ≤ A[2^n]` and
`2 • I (n + 1) ⊆ I n` for every `n`, yet its inverse limit is isomorphic to `ZMod 2`. -/
theorem exists_nontrivial_addCircle_nonSaturated_twoTorsion :
    ∃ (I : ℕ → AddSubgroup (AddCircle (1 : ℚ)))
      (hstep : ∀ n : ℕ, ∀ a ∈ I (n + 1), 2 • a ∈ I n),
      I 0 = ⊥ ∧ I 1 = ⊥ ∧
      (∀ n : ℕ, I (n + 2) = torsionSubgroup (2 ^ (n + 1)) (AddCircle (1 : ℚ))) ∧
      (∀ n : ℕ, I n ≤ torsionSubgroup (2 ^ n) (AddCircle (1 : ℚ))) ∧
      Nontrivial (saturatedQuotientLimit 2 (AddCircle (1 : ℚ)) I hstep) ∧
      Nonempty (saturatedQuotientLimit 2 (AddCircle (1 : ℚ)) I hstep ≃+ ZMod 2) ∧
      ∃ x : saturatedQuotientLimit 2 (AddCircle (1 : ℚ)) I hstep, x ≠ 0 ∧ 2 • x = 0 := by
  refine ⟨nonSaturatedSubgroup, nonSaturatedSubgroup_step, rfl, rfl, fun _ ↦ rfl,
    nonSaturatedSubgroup_le, ?_⟩
  let L := saturatedQuotientLimit 2 (AddCircle (1 : ℚ)) nonSaturatedSubgroup
    nonSaturatedSubgroup_step
  let gen_pt (n : ℕ) : torsionSubgroup (2 ^ (n + 1)) (AddCircle (1 : ℚ)) :=
    ⟨((1 / (2 ^ (n + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ)), addCircle_two_pow_div_mem n⟩
  have htr (n : ℕ) : tateTransition 2 (AddCircle (1 : ℚ)) (n + 1) (gen_pt (n + 1)) = gen_pt n :=
    Subtype.ext (addCircle_two_pow_div_step n)
  let gen : L :=
    ⟨fun | 0 => 0 | n + 1 => QuotientAddGroup.mk (gen_pt n), fun
      | 0 => by
        change QuotientAddGroup.mk (tateTransition 2 (AddCircle (1 : ℚ)) 0 (gen_pt 0)) = 0
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
          show (tateTransition 2 (AddCircle (1 : ℚ)) 0 (gen_pt 0)).1 = 0 by
            simpa [tateTransition, gen_pt] using addCircle_half_mem_two_torsion.1]
        exact zero_mem _
      | n + 1 => by
        change QuotientAddGroup.mk
          (tateTransition 2 (AddCircle (1 : ℚ)) (n + 1) (gen_pt (n + 1))) =
          QuotientAddGroup.mk (gen_pt n)
        rw [htr n]⟩
  have hgen_ne : gen ≠ 0 := fun h ↦ addCircle_two_pow_div_notMem 0
    ((QuotientAddGroup.eq_zero_iff (gen_pt 0)).mp (congrArg (fun z : L ↦ z.1 1) h))
  have hgen_two : 2 • gen = 0 := by
    ext n; rw [saturatedQuotientLimit_nsmul_val, saturatedQuotientLimit_zero_val]
    rcases n with _ | _ | n
    · exact smul_zero 2
    · change 2 • QuotientAddGroup.mk (gen_pt 0) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      change 2 • (gen_pt 0).1 ∈ nonSaturatedSubgroup 1
      rw [show 2 • (gen_pt 0).1 = 0 by simpa [gen_pt] using addCircle_half_mem_two_torsion.1]
      exact zero_mem _
    · change 2 • QuotientAddGroup.mk (gen_pt (n + 1)) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      change 2 • (gen_pt (n + 1)).1 ∈ nonSaturatedSubgroup (n + 2)
      rw [addCircle_two_pow_div_step n]; exact addCircle_two_pow_div_mem n
  have hL_dich : ∀ x : L, x = 0 ∨ x = gen := fun x ↦ by
    obtain ⟨a1, ha1⟩ := QuotientAddGroup.mk_surjective (x.1 1)
    have hup (t : L) (ht0 : x.1 1 = t.1 1)
        (hbad : ∀ n (a : torsionSubgroup (2 ^ (n + 2)) (AddCircle (1 : ℚ))),
          x.1 (n + 2) = QuotientAddGroup.mk a → x.1 (n + 1) = t.1 (n + 1) →
          QuotientAddGroup.mk a = t.1 (n + 2)) : x = t := by
      ext n; rcases n with _ | n
      · rw [← x.2 0, ht0, t.2 0]
      · induction n with
        | zero => exact ht0
        | succ n ih =>
          obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.1 (n + 2))
          exact ha.symm.trans (hbad n a ha.symm ih)
    rcases addCircle_nonSaturated_level_dichotomy 0 a1 with h0 | h1
    · left; refine hup 0 (ha1.symm.trans h0) fun n a ha ih ↦ ?_
      rcases addCircle_nonSaturated_level_dichotomy (n + 1) a with ha0 | ha_gen
      · exact ha0
      · exfalso; have hstep := x.2 (n + 1); rw [ha, ha_gen, ih] at hstep
        change QuotientAddGroup.mk
          (tateTransition 2 (AddCircle (1 : ℚ)) (n + 1) (gen_pt (n + 1))) = 0 at hstep
        rw [htr n, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hstep
        exact addCircle_two_pow_div_notMem n hstep
    · right; refine hup gen (ha1.symm.trans h1) fun n a ha ih ↦ ?_
      rcases addCircle_nonSaturated_level_dichotomy (n + 1) a with ha0 | ha_gen
      · exfalso; have hstep := x.2 (n + 1); rw [ha, ha0, map_zero, ih] at hstep
        exact addCircle_two_pow_div_notMem n
          ((QuotientAddGroup.eq_zero_iff (gen_pt n)).mp hstep.symm)
      · exact ha_gen
  let φ : ZMod 2 →+ L := AddMonoidHom.mk' (fun z ↦ z.val • gen) fun a b ↦ by
    fin_cases a <;> fin_cases b
    · change (0 : ℕ) • gen = (0 : ℕ) • gen + (0 : ℕ) • gen; simp
    · change (1 : ℕ) • gen = (0 : ℕ) • gen + (1 : ℕ) • gen; simp
    · change (1 : ℕ) • gen = (1 : ℕ) • gen + (0 : ℕ) • gen; simp
    · change (0 : ℕ) • gen = (1 : ℕ) • gen + (1 : ℕ) • gen
      rw [zero_nsmul, one_nsmul, ← two_nsmul, hgen_two]
  have hφ_bij : Function.Bijective φ :=
    ⟨fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      · exact False.elim (hgen_ne (by
          change (0 : ℕ) • gen = (1 : ℕ) • gen at hab; simpa using hab.symm))
      · exact False.elim (hgen_ne (by
          change (1 : ℕ) • gen = (0 : ℕ) • gen at hab; simpa using hab)),
     fun x ↦ by rcases hL_dich x with rfl | rfl; exacts [⟨0, by simp [φ]⟩,
       ⟨1, by change (1 : ℕ) • gen = gen; simp⟩]⟩
  exact ⟨⟨⟨gen, 0, hgen_ne⟩⟩, ⟨(AddEquiv.ofBijective φ hφ_bij).symm⟩, ⟨gen, hgen_ne, hgen_two⟩⟩

/-! ### 3. Prime-to-`N` push-pull surjectivity -/

/-- Explicit Bezout right inverse for `push` when `push (pull y) = d • y`, `Nat.Coprime d N`, and
`N • y = 0` for all `y : M₂`. -/
theorem rightInverse_of_push_pull_eq_nsmul_of_coprime {M₁ M₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup M₂] (pull : M₂ →+ M₁) (push : M₁ →+ M₂) {d N : ℕ}
    (hcop : Nat.Coprime d N) (hN : ∀ y : M₂, N • y = 0)
    (hpp : ∀ y : M₂, push (pull y) = d • y) :
    Function.RightInverse (fun y : M₂ ↦ Nat.gcdA d N • pull y) push := fun y ↦ by
  rw [map_zsmul, hpp y, ← natCast_zsmul, smul_smul, mul_comm]
  exact bezout_zsmul_eq_self hcop (hN y)

/-- If `pull : M₂ →+ M₁` and `push : M₁ →+ M₂` satisfy `push (pull y) = d • y` with
`Nat.Coprime d N` and `N • y = 0` for all `y : M₂`, then `push` is surjective. -/
theorem surjective_of_push_pull_eq_nsmul_of_coprime {M₁ M₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup M₂] (pull : M₂ →+ M₁) (push : M₁ →+ M₂) {d N : ℕ}
    (hcop : Nat.Coprime d N) (hN : ∀ y : M₂, N • y = 0)
    (hpp : ∀ y : M₂, push (pull y) = d • y) : Function.Surjective push :=
  (rightInverse_of_push_pull_eq_nsmul_of_coprime pull push hcop hN hpp).surjective

/-- Mod-`N` quotient surjectivity: if `push (pull y) = d • y` with `Nat.Coprime d N`, then the
induced map `M₁ / N M₁ →+ M₂ / N M₂` is surjective without assuming `N • M₂ = 0`. -/
theorem surjective_quotientMap_of_push_pull_eq_nsmul {M₁ M₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup M₂] (pull : M₂ →+ M₁) (push : M₁ →+ M₂) {d N : ℕ}
    (hcop : Nat.Coprime d N) (hpp : ∀ y : M₂, push (pull y) = d • y) :
    Function.Surjective
      (QuotientAddGroup.map (nsmulRangeSubgroup N M₁) (nsmulRangeSubgroup N M₂) push
        (nsmulRangeSubgroup_le_comap N push)) := by
  refine surjective_of_push_pull_eq_nsmul_of_coprime
    (QuotientAddGroup.map (nsmulRangeSubgroup N M₂) (nsmulRangeSubgroup N M₁) pull
      (nsmulRangeSubgroup_le_comap N pull))
    (QuotientAddGroup.map (nsmulRangeSubgroup N M₁) (nsmulRangeSubgroup N M₂) push
      (nsmulRangeSubgroup_le_comap N push)) hcop (fun q ↦ ?_) (fun q ↦ ?_)
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨y, rfl⟩
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (push (pull y)) = d • QuotientAddGroup.mk y
    rw [hpp y, QuotientAddGroup.mk_nsmul]

/-- Positive and negative witnesses for prime-to-`N` push-pull surjectivity on `ℤ` and `ZMod 2`:
multiplication by `3` on `ℤ` is surjective modulo `2` (`gcd(3, 2) = 1`), whereas multiplication by
`2` on `ZMod 2` fails to be surjective. -/
theorem exists_nontrivial_push_pull_surjective_and_not_surjective :
    (Nontrivial ℤ ∧ Nontrivial (ZMod 2)) ∧
      Function.Surjective
        (QuotientAddGroup.map (nsmulRangeSubgroup 2 ℤ) (nsmulRangeSubgroup 2 ℤ)
          (nsmulAddMonoidHom (α := ℤ) 3)
          (nsmulRangeSubgroup_le_comap 2 (nsmulAddMonoidHom (α := ℤ) 3))) ∧
      ¬ Function.Surjective (nsmulAddMonoidHom (α := ZMod 2) 2) := by
  refine ⟨⟨inferInstance, inferInstance⟩,
    surjective_quotientMap_of_push_pull_eq_nsmul
      (AddMonoidHom.id ℤ) (nsmulAddMonoidHom 3) (by decide) fun _ ↦ rfl, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h 1; exact one_ne_zero (hx.symm.trans (by fin_cases x <;> decide))

end AddCommGroup

namespace AlgebraicGeometry.AlgebraicCycle

open CategoryTheory

/-- Additive group homomorphism `Z(X; R) →+ Z(Y; R)` given by cycle pushforward along a
quasi-compact morphism `f : X ⟶ Y` with height weights. -/
noncomputable def mapHeightHom {X Y : Scheme.{u}} (R : Type*) [Ring R] (f : X ⟶ Y)
    [QuasiCompact f] : AlgebraicCycle X R →+ AlgebraicCycle Y R :=
  AddMonoidHom.mk' (map f Order.height Order.height) (map_add f Order.height Order.height)

/-- Evaluating `mapHeightHom R f` agrees with `AlgebraicCycle.map f Order.height Order.height`. -/
@[simp, grind =] theorem mapHeightHom_apply {X Y : Scheme.{u}} (R : Type*) [Ring R] (f : X ⟶ Y)
    [QuasiCompact f] (c : AlgebraicCycle X R) :
    mapHeightHom R f c = map f Order.height Order.height c := rfl

/-- **Prime-to-`N` cycle pushforward surjectivity for finite flat morphisms.** Let `f : X ⟶ Y` be
a finite flat morphism over `Spec k` of constant rank `d` coprime to `N` between schemes locally of
finite type over `k`. Then the induced cycle pushforward on `mod-N` cycle groups
`Z(X; ℤ) / N Z(X; ℤ) →+ Z(Y; ℤ) / N Z(Y; ℤ)` is surjective. -/
theorem surjective_modN_map_height_of_finite_flat {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsFinite f] [Flat f] {d N : ℕ} (hf : ∀ y : Y, f.finrank y = d) (hcop : Nat.Coprime d N) :
    Function.Surjective
      (QuotientAddGroup.map (AddCommGroup.nsmulRangeSubgroup N (AlgebraicCycle X ℤ))
        (AddCommGroup.nsmulRangeSubgroup N (AlgebraicCycle Y ℤ)) (mapHeightHom ℤ f)
        (AddCommGroup.nsmulRangeSubgroup_le_comap N (mapHeightHom ℤ f))) :=
  AddCommGroup.surjective_quotientMap_of_push_pull_eq_nsmul
    (flatPullback f) (mapHeightHom ℤ f) hcop (fun c ↦ map_height_flatPullback k f hf c)

end AlgebraicGeometry.AlgebraicCycle
