module

public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Nat.Nth

/-!
# The Erdős–Rado Canonical Ramsey Theorem

This module develops canonical colorings on finite subsets of `ℕ`, proves the **Erdős–Rado
Canonical Ramsey Theorem** for arbitrary colorings of `[A]^k`, derives its subtype variants and
finite-range Ramsey corollary, and constructs `[ℕ]^2` witnesses for `{0}`, `{1}`, `{0, 1}`, `∅`.

## Main declarations

- `Finset.IsCanonicalOn`, `Finset.isCanonicalOn_def`, `Finset.isCanonicalOn_iff`,
  `Finset.IsCanonicalOn.mono`, `Finset.IsCanonicalOn.apply_eq_iff`, `Finset.isCanonicalOn_zero`,
  `Finset.isCanonicalOn_empty_iff`, `Finset.isCanonicalOn_univ_iff`,
  `Finset.isCanonicalOn_empty_iff_isMonochromatic`, `Finset.IsCanonicalOn.eq_of_infinite`,
  `Finset.IsCanonicalOn.comp_image_of_strictMono`: canonical predicate and core API.
- `Finset.exists_infinite_isCanonicalOn`, `Finset.exists_infinite_isCanonicalOn_subtype`,
  `Finset.exists_infinite_isCanonicalOn_subtype_card`: Erdős–Rado theorem and subtype variants.
- `Finset.IsCanonicalOn.eq_empty_of_finite_image`,
  `Finset.exists_infinite_isCanonicalOn_empty_of_finite_image`,
  `Finset.exists_infinite_isCanonicalOn_empty_of_finite_range`: finite-range Ramsey corollaries.
- `Finset.isCanonicalOn_two_min_univ`, `Finset.isCanonicalOn_two_max_univ`,
  `Finset.isCanonicalOn_two_sum_pow_two`, `Finset.not_isCanonicalOn_two_sum_univ`,
  `Finset.eq_of_isCanonicalOn_two_sum`, `Finset.isCanonicalOn_two_const_univ`: `[ℕ]^2` witnesses.
-/

namespace Finset

/-! ### 1. Definition and Basic API for `IsCanonicalOn` -/

section Basic

/-- A coloring `φ : Finset ℕ → α` is *canonical on `M : Set ℕ` with support `I : Finset (Fin k)`*
(at arity `k`) if for all `k`-element subsets `s, t ⊆ M`, `φ s = φ t` holds if and only if the
increasing enumerations `s.orderEmbOfFin hs` and `t.orderEmbOfFin ht` agree on every index in
`I`. -/
@[expose] public def IsCanonicalOn {α : Type*} (k : ℕ) (φ : Finset ℕ → α) (M : Set ℕ)
    (I : Finset (Fin k)) : Prop :=
  ∀ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k),
    (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M →
      (φ s = φ t ↔ ∀ i ∈ I, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i)

/-- Definitional equality for `Finset.IsCanonicalOn`. -/
public theorem isCanonicalOn_def {α : Type*} (k : ℕ) (φ : Finset ℕ → α) (M : Set ℕ)
    (I : Finset (Fin k)) :
    IsCanonicalOn k φ M I = (∀ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k),
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M →
        (φ s = φ t ↔ ∀ i ∈ I, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i)) := rfl

/-- Characterization of `Finset.IsCanonicalOn`. -/
public theorem isCanonicalOn_iff {α : Type*} {k : ℕ} {φ : Finset ℕ → α} {M : Set ℕ}
    {I : Finset (Fin k)} :
    IsCanonicalOn k φ M I ↔ ∀ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k),
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M →
        (φ s = φ t ↔ ∀ i ∈ I, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i) := Iff.rfl

/-- Downward subset monotonicity of `Finset.IsCanonicalOn`. -/
public theorem IsCanonicalOn.mono {α : Type*} {k : ℕ} {φ : Finset ℕ → α} {M M' : Set ℕ}
    {I : Finset (Fin k)} (hM : IsCanonicalOn k φ M I) (hM' : M' ⊆ M) :
    IsCanonicalOn k φ M' I :=
  fun s t hs ht hsM' htM' ↦ hM s t hs ht (hsM'.trans hM') (htM'.trans hM')

/-- Application lemma for `Finset.IsCanonicalOn` with implicit `s` and `t`. -/
public theorem IsCanonicalOn.apply_eq_iff {α : Type*} {k : ℕ} {φ : Finset ℕ → α} {M : Set ℕ}
    {I : Finset (Fin k)} (hM : IsCanonicalOn k φ M I) {s t : Finset ℕ}
    (hs : s.card = k) (ht : t.card = k) (hsM : (s : Set ℕ) ⊆ M) (htM : (t : Set ℕ) ⊆ M) :
    φ s = φ t ↔ ∀ i ∈ I, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i :=
  hM s t hs ht hsM htM

/-- At arity `k = 0`, every coloring is canonical on every set `M`. -/
public theorem isCanonicalOn_zero {α : Type*} (φ : Finset ℕ → α) (M : Set ℕ)
    (I : Finset (Fin 0)) :
    IsCanonicalOn 0 φ M I := fun s t hs ht _ _ ↦ by
  have hs0 := Finset.card_eq_zero.mp hs; have ht0 := Finset.card_eq_zero.mp ht; subst hs0 ht0; simp

/-- Canonicality with empty index set `I = ∅` means `φ` is constant on `k`-element subsets of
`M`. -/
public theorem isCanonicalOn_empty_iff {α : Type*} {k : ℕ} {φ : Finset ℕ → α} {M : Set ℕ} :
    IsCanonicalOn k φ M ∅ ↔ ∀ (s t : Finset ℕ), s.card = k → t.card = k →
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M → φ s = φ t := by simp [isCanonicalOn_iff]

/-- Canonicality with full index set `I = Finset.univ` means `φ` is injective on `k`-element
subsets of `M`. -/
public theorem isCanonicalOn_univ_iff {α : Type*} {k : ℕ} {φ : Finset ℕ → α} {M : Set ℕ} :
    IsCanonicalOn k φ M Finset.univ ↔ ∀ (s t : Finset ℕ), s.card = k → t.card = k →
      (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M → (φ s = φ t ↔ s = t) := by
  have hemb : ∀ {s t : Finset ℕ} (hs : s.card = k) (ht : t.card = k),
      (∀ i ∈ (Finset.univ : Finset (Fin k)), s.orderEmbOfFin hs i = t.orderEmbOfFin ht i) ↔
        s = t := fun {s t} hs ht ↦
    ⟨fun heq ↦ by
      rw [← Finset.image_orderEmbOfFin_univ s hs, ← Finset.image_orderEmbOfFin_univ t ht]
      exact congrArg (Finset.image · Finset.univ) (funext fun i ↦ heq i (Finset.mem_univ i)),
     fun hst i _ ↦ by subst hst; rfl⟩
  exact ⟨fun h s t hs ht hsM htM ↦ (h.apply_eq_iff hs ht hsM htM).trans (hemb hs ht),
    fun h s t hs ht hsM htM ↦ (h s t hs ht hsM htM).trans (hemb hs ht).symm⟩

/-- On an infinite set `M : Set ℕ`, canonicality with `I = ∅` is equivalent to
`Set.IsMonochromatic` from `PaperLib.SetTheory.Cardinal.PartitionCalculus`. -/
public theorem isCanonicalOn_empty_iff_isMonochromatic {α : Type*} {k : ℕ} {φ : Finset ℕ → α}
    {M : Set ℕ} (hM : M.Infinite) :
    IsCanonicalOn k φ M ∅ ↔ Set.IsMonochromatic k (fun s ↦ φ s.1) M := by
  rw [isCanonicalOn_empty_iff, Set.isMonochromatic_iff]
  constructor
  · intro h
    let s₀ := Finset.univ.image fun i : Fin k ↦ Nat.nth (· ∈ M) i.1
    have hs₀c : s₀.card = k := (Finset.card_image_of_injective _ fun _ _ hab ↦
      Fin.ext ((Nat.nth_strictMono hM).injective hab)).trans (by simp)
    have hs₀M : (s₀ : Set ℕ) ⊆ M := fun _ hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
      exact Nat.nth_mem_of_infinite hM i.1
    exact ⟨φ s₀, fun s hsM ↦ h s.1 s₀ s.2 hs₀c hsM hs₀M⟩
  · rintro ⟨a, ha⟩ s t hs ht hsM htM; exact (ha ⟨s, hs⟩ hsM).trans (ha ⟨t, ht⟩ htM).symm

private lemma card_image_univ_of_strictMono {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    (Finset.univ.image f).card = k :=
  (Finset.card_image_of_injective _ hf.injective).trans (by simp)

private lemma orderEmbOfFin_image_univ_apply {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f)
    (hs : (Finset.univ.image f).card = k) (i : Fin k) :
    (Finset.univ.image f).orderEmbOfFin hs i = f i :=
  congrFun (Finset.orderEmbOfFin_unique hs
    (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ j)) hf).symm i

private lemma card_image_of_strictMonoOn {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y) : (s.image f).card = s.card :=
  Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
    rcases lt_trichotomy x y with h | rfl | h
    exacts [absurd hxy (hf x hx y hy h).ne, rfl, absurd hxy.symm (hf y hy x hx h).ne]

private lemma orderEmbOfFin_image_of_strictMonoOn {k : ℕ} {s : Finset ℕ} (hs : s.card = k)
    {f : ℕ → ℕ} (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y) (hsf : (s.image f).card = k)
    (i : Fin k) : (s.image f).orderEmbOfFin hsf i = f (s.orderEmbOfFin hs i) :=
  congrFun (Finset.orderEmbOfFin_unique hsf
    (fun j ↦ Finset.mem_image_of_mem f (Finset.orderEmbOfFin_mem s hs j))
    (fun a b hab ↦ hf _ (Finset.orderEmbOfFin_mem s hs a) _ (Finset.orderEmbOfFin_mem s hs b)
      ((s.orderEmbOfFin hs).strictMono hab))).symm i

/-- Pushforward of `Finset.IsCanonicalOn` along a strictly monotone map `g : ℕ → ℕ`. -/
public theorem IsCanonicalOn.comp_image_of_strictMono {α : Type*} {k : ℕ} {φ : Finset ℕ → α}
    {g : ℕ → ℕ} (hg : StrictMono g) {M₀ : Set ℕ} {I : Finset (Fin k)}
    (h : IsCanonicalOn k (fun s ↦ φ (s.image g)) M₀ I) : IsCanonicalOn k φ (g '' M₀) I := by
  classical
  intro s t hs ht hsM htM
  have pull : ∀ (r : Finset ℕ), r.card = k → (r : Set ℕ) ⊆ g '' M₀ →
      ∃ r₀ : Finset ℕ, r₀.card = k ∧ (r₀ : Set ℕ) ⊆ M₀ ∧ r₀.image g = r := fun r hr hrM ↦ by
    choose pre hpreM hpreg using fun x : r ↦ hrM x.2
    have hinj : Function.Injective pre :=
      fun x y hxy ↦ Subtype.ext ((hpreg x).symm.trans (congrArg g hxy |>.trans (hpreg y)))
    refine ⟨r.attach.image pre, (Finset.card_image_of_injective _ hinj).trans
        (by rw [Finset.card_attach, hr]), fun a ha ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, -, rfl⟩; exact hpreM x
    · ext y; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨a, ha, hx⟩, hy⟩ ↦ (hy ▸ hx ▸ hpreg ⟨a, ha⟩).symm ▸ ha,
        fun hy ↦ ⟨pre ⟨y, hy⟩, ⟨y, hy, rfl⟩, hpreg ⟨y, hy⟩⟩⟩
  obtain ⟨s₀, hs₀, hs₀M, rfl⟩ := pull s hs hsM; obtain ⟨t₀, ht₀, ht₀M, rfl⟩ := pull t ht htM
  rw [h.apply_eq_iff hs₀ ht₀ hs₀M ht₀M]; refine forall₂_congr fun i _ ↦ ?_
  rw [orderEmbOfFin_image_of_strictMonoOn hs₀ (fun _ _ _ _ h ↦ hg h) hs i,
    orderEmbOfFin_image_of_strictMonoOn ht₀ (fun _ _ _ _ h ↦ hg h) ht i, hg.injective.eq_iff]

/-- Uniqueness of the canonical index set `I` on any infinite set `M : Set ℕ`. -/
public theorem IsCanonicalOn.eq_of_infinite {α : Type*} {k : ℕ} {φ : Finset ℕ → α} {M : Set ℕ}
    {I J : Finset (Fin k)} (hM : M.Infinite) (hI : IsCanonicalOn k φ M I)
    (hJ : IsCanonicalOn k φ M J) : I = J := by
  have sub_of : ∀ {A B}, IsCanonicalOn k φ M A → IsCanonicalOn k φ M B → A ⊆ B :=
    fun {A B} hA hB i hiA ↦ by
      by_contra hiB
      let e := Nat.nth (· ∈ M); have he : StrictMono e := Nat.nth_strictMono hM
      let f₁ : Fin k → ℕ := fun j ↦ if j.1 < i.1 then e j.1 else e (j.1 + 1)
      let f₂ : Fin k → ℕ := fun j ↦ if j.1 ≤ i.1 then e j.1 else e (j.1 + 1)
      have hf₁ : StrictMono f₁ := fun _ _ h ↦ by dsimp [f₁]; split_ifs <;> exact he (by omega)
      have hf₂ : StrictMono f₂ := fun _ _ h ↦ by dsimp [f₂]; split_ifs <;> exact he (by omega)
      let s₁ := Finset.univ.image f₁; let s₂ := Finset.univ.image f₂
      have hs₁ := card_image_univ_of_strictMono hf₁; have hs₂ := card_image_univ_of_strictMono hf₂
      have hs₁M : (s₁ : Set ℕ) ⊆ M := fun _ hx ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨_, -, rfl⟩
        dsimp [f₁]; split_ifs <;> exact Nat.nth_mem_of_infinite hM _
      have hs₂M : (s₂ : Set ℕ) ⊆ M := fun _ hx ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨_, -, rfl⟩
        dsimp [f₂]; split_ifs <;> exact Nat.nth_mem_of_infinite hM _
      have hφ : φ s₁ = φ s₂ := (hB.apply_eq_iff hs₁ hs₂ hs₁M hs₂M).mpr fun j hjB ↦ by
        rw [orderEmbOfFin_image_univ_apply hf₁ hs₁ j, orderEmbOfFin_image_univ_apply hf₂ hs₂ j]
        have hji : j ≠ i := fun hji ↦ hiB (hji ▸ hjB)
        dsimp [f₁, f₂]; split_ifs <;> [rfl; omega; exact absurd (Fin.ext (by omega)) hji; rfl]
      have heq := (hA.apply_eq_iff hs₁ hs₂ hs₁M hs₂M).mp hφ i hiA
      rw [orderEmbOfFin_image_univ_apply hf₁ hs₁ i, orderEmbOfFin_image_univ_apply hf₂ hs₂ i] at heq
      exact (show f₂ i < f₁ i by
        dsimp [f₁, f₂]; simp only [lt_irrefl, ↓reduceIte, le_rfl]; exact he (Nat.lt_succ_self _)
        ).ne heq.symm
  exact Finset.Subset.antisymm (sub_of hI hJ) (sub_of hJ hI)

end Basic

/-! ### 2. Erdős–Rado Canonical Ramsey Theorem -/

section ErdosRado

private lemma exists_superset_card_mul_two {k m : ℕ} (hm : m ≤ 2 * k) {u : Finset ℕ}
    (hu : u.card = m) : ∃ (w : Finset ℕ) (hw : w.card = 2 * k),
      ∀ i : Fin m, w.orderEmbOfFin hw (Fin.castLE hm i) = u.orderEmbOfFin hu i := by
  let M₀ := u.sup (fun n ↦ n) + 1; let w := u ∪ Finset.Ico M₀ (M₀ + (2 * k - m))
  have hdisj : Disjoint u (Finset.Ico M₀ (M₀ + (2 * k - m))) :=
    Finset.disjoint_left.mpr fun _ hx ht ↦ by
      have := Finset.le_sup (f := fun n ↦ n) hx; have := (Finset.mem_Ico.mp ht).1; omega
  have hw : w.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hu, Nat.card_Ico, Nat.add_sub_cancel_left]; omega
  let f : Fin (2 * k) → ℕ :=
    fun j ↦ if hj : j.1 < m then u.orderEmbOfFin hu ⟨j.1, hj⟩ else M₀ + (j.1 - m)
  have hf_mem : ∀ j, f j ∈ w := fun j ↦ by
    dsimp only [f]; split_ifs with hj
    · exact Finset.mem_union_left _ (Finset.orderEmbOfFin_mem u hu ⟨j.1, hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]; split_ifs with ha hb hb
    · exact (u.orderEmbOfFin hu).strictMono (Fin.mk_lt_mk.mpr hab)
    · have := Finset.le_sup (f := fun n ↦ n) (Finset.orderEmbOfFin_mem u hu ⟨a.1, ha⟩); omega
    · exact absurd (Nat.lt_trans hab hb) ha
    · have : a.1 < b.1 := hab; exact Nat.add_lt_add_left (by omega) M₀
  refine ⟨w, hw, fun i ↦ ?_⟩
  rw [congrFun (Finset.orderEmbOfFin_unique hw hf_mem hf_mono).symm (Fin.castLE hm i)]
  dsimp only [f]; simp only [Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta]

private def OrderTypeEqInv {α : Type*} (k : ℕ) (ψ : Finset ℕ → α) : Prop :=
  ∀ ⦃m : ℕ⦄, m ≤ 2 * k → ∀ ⦃u u' : Finset ℕ⦄ (hu : u.card = m) (hu' : u'.card = m)
    (J₁ J₂ : Finset (Fin m)), J₁.card = k → J₂.card = k →
      (ψ (J₁.image (u.orderEmbOfFin hu)) = ψ (J₂.image (u.orderEmbOfFin hu)) ↔
       ψ (J₁.image (u'.orderEmbOfFin hu')) = ψ (J₂.image (u'.orderEmbOfFin hu')))

private lemma exists_strictMono_orderTypeEqInv {α : Type*} (k : ℕ) (φ : Finset ℕ → α) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ OrderTypeEqInv k (fun s ↦ φ (s.image g)) := by
  classical
  let P := {J : Finset (Fin (2 * k)) // J.card = k}
  let c : {u : Finset ℕ // u.card = 2 * k} → (P × P → Bool) := fun u p ↦
    decide (φ (p.1.1.image (u.1.orderEmbOfFin u.2)) = φ (p.2.1.image (u.1.orderEmbOfFin u.2)))
  obtain ⟨g, hg, hmono⟩ := Set.exists_strictMono_isMonochromatic_range c
  obtain ⟨a, ha⟩ := Set.isMonochromatic_iff.mp hmono
  refine ⟨g, hg, fun m hm u u' hu hu' J₁ J₂ hJ₁ hJ₂ ↦ ?_⟩
  obtain ⟨w, hw, hwu⟩ := exists_superset_card_mul_two hm hu
  obtain ⟨w', hw', hwu'⟩ := exists_superset_card_mul_two hm hu'
  let emb : Fin m ↪ Fin (2 * k) := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have hw_eq : ∀ (r : Finset ℕ) (hr : r.card = m) (z : Finset ℕ) (hz : z.card = 2 * k),
      (∀ i, z.orderEmbOfFin hz (Fin.castLE hm i) = r.orderEmbOfFin hr i) →
      ∀ (J : Finset (Fin m)) (hzg : (z.image g).card = 2 * k), (J.map emb).image
        ((z.image g).orderEmbOfFin hzg) = (J.image (r.orderEmbOfFin hr)).image g :=
    fun r hr z hz hzr J hzg ↦ by
      ext x; simp only [Finset.mem_image, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, ⟨i, hiJ, rfl⟩, h⟩ ↦ ?_, fun ⟨_, ⟨i, hiJ, rfl⟩, h⟩ ↦ ⟨Fin.castLE hm i,
        ⟨i, hiJ, rfl⟩, by rw [← h, orderEmbOfFin_image_of_strictMonoOn hz
          (fun _ _ _ _ l ↦ hg l) hzg, hzr]⟩⟩
      rw [← h, orderEmbOfFin_image_of_strictMonoOn hz (fun _ _ _ _ l ↦ hg l) hzg, hzr]
      exact ⟨r.orderEmbOfFin hr i, ⟨i, hiJ, rfl⟩, rfl⟩
  have hc_val : ∀ (z : Finset ℕ) (hzg : (z.image g).card = 2 * k), c ⟨z.image g, hzg⟩ = a :=
    fun z hzg ↦ ha ⟨z.image g, hzg⟩ fun _ hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, -, rfl⟩; exact Set.mem_range_self y
  have hwg := (Finset.card_image_of_injective _ hg.injective).trans hw
  have hw'g := (Finset.card_image_of_injective _ hg.injective).trans hw'
  have hbool := congrFun ((hc_val w hwg).trans (hc_val w' hw'g).symm)
    (⟨J₁.map emb, (Finset.card_map _).trans hJ₁⟩, ⟨J₂.map emb, (Finset.card_map _).trans hJ₂⟩)
  dsimp [c] at hbool; rw [hw_eq u hu w hw hwu J₁ hwg, hw_eq u hu w hw hwu J₂ hwg,
    hw_eq u' hu' w' hw' hwu' J₁ hw'g, hw_eq u' hu' w' hw' hwu' J₂ hw'g] at hbool
  simpa only [decide_eq_decide] using hbool

private lemma OrderTypeEqInv.image_eq_iff_of_strictMonoOn {α : Type*} {k : ℕ}
    {ψ : Finset ℕ → α} (hψ : OrderTypeEqInv k ψ) {s t : Finset ℕ} (hs : s.card = k)
    (ht : t.card = k) {f : ℕ → ℕ} (hf : ∀ x ∈ s ∪ t, ∀ y ∈ s ∪ t, x < y → f x < f y) :
    ψ s = ψ t ↔ ψ (s.image f) = ψ (t.image f) := by
  classical
  let u := s ∪ t; let m := u.card
  have hm : m ≤ 2 * k := (Finset.card_union_le s t).trans_eq (by rw [hs, ht, two_mul])
  let u' := u.image f; have hu' : u'.card = m := card_image_of_strictMonoOn hf
  let J₁ := Finset.univ.filter fun i : Fin m ↦ u.orderEmbOfFin rfl i ∈ s
  let J₂ := Finset.univ.filter fun i : Fin m ↦ u.orderEmbOfFin rfl i ∈ t
  have hJ_im : ∀ r ⊆ u, (Finset.univ.filter fun i : Fin m ↦ u.orderEmbOfFin rfl i ∈ r).image
      (u.orderEmbOfFin rfl) = r := fun r hru ↦ by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hxr ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Set.mem_range.mp
      ((Finset.range_orderEmbOfFin u rfl).ge (Finset.mem_coe.mpr (hru hxr)))
    exact ⟨i, hxr, rfl⟩
  have hJ₁_im := hJ_im s Finset.subset_union_left; have hJ₂_im := hJ_im t Finset.subset_union_right
  have hJc : ∀ {r : Finset ℕ} {J : Finset (Fin m)}, J.image (u.orderEmbOfFin rfl) = r →
      r.card = k → J.card = k := fun hJr hr ↦ by
    rw [← Finset.card_image_of_injective _ (u.orderEmbOfFin rfl).injective, hJr, hr]
  have hJ_im' : ∀ {r : Finset ℕ} {J : Finset (Fin m)}, J.image (u.orderEmbOfFin rfl) = r →
      J.image (u'.orderEmbOfFin hu') = r.image f := fun {r J} hJr ↦ by
    rw [← hJr]; ext y; simp only [Finset.mem_image]
    refine ⟨fun ⟨i, hiJ, h⟩ ↦ ?_, fun ⟨_, ⟨i, hiJ, hx⟩, hy⟩ ↦
      ⟨i, hiJ, by rw [← hy, ← hx, orderEmbOfFin_image_of_strictMonoOn rfl hf hu' i]⟩⟩
    rw [← h, orderEmbOfFin_image_of_strictMonoOn rfl hf hu' i]
    exact ⟨u.orderEmbOfFin rfl i, ⟨i, hiJ, rfl⟩, rfl⟩
  have hinv := hψ hm rfl hu' J₁ J₂ (hJc hJ₁_im hs) (hJc hJ₂_im ht)
  rwa [hJ₁_im, hJ₂_im, hJ_im' hJ₁_im, hJ_im' hJ₂_im] at hinv

private lemma single_coord_pattern {k : ℕ} (j : Fin k) {s t : Finset ℕ}
    (hs : s.card = k) (ht : t.card = k)
    (hagree : ∀ i : Fin k, i ≠ j → s.orderEmbOfFin hs i = t.orderEmbOfFin ht i)
    (hlt : s.orderEmbOfFin hs j < t.orderEmbOfFin ht j) :
    ∃ (u : Finset ℕ) (hu : u.card = k + 1),
      (Finset.univ.erase ⟨j.1 + 1, by omega⟩ : Finset (Fin (k + 1))).image
          (u.orderEmbOfFin hu) = s ∧
      (Finset.univ.erase ⟨j.1, by omega⟩ : Finset (Fin (k + 1))).image
          (u.orderEmbOfFin hu) = t := by
  let e : Fin (k + 1) → ℕ := fun a ↦
    if ha : a.1 ≤ j.1 then s.orderEmbOfFin hs ⟨a.1, Nat.lt_of_le_of_lt ha j.2⟩
    else if a.1 = j.1 + 1 then t.orderEmbOfFin ht j else s.orderEmbOfFin hs ⟨a.1 - 1, by omega⟩
  have he_mono : StrictMono e := fun a b hab ↦ by
    have hab' : a.1 < b.1 := hab; dsimp only [e]
    by_cases ha : a.1 ≤ j.1 <;> by_cases hb : b.1 ≤ j.1 <;> simp only [ha, hb, ↓reduceDIte]
    · exact (s.orderEmbOfFin hs).strictMono (Fin.mk_lt_mk.mpr hab')
    · split_ifs
      · exact ((s.orderEmbOfFin hs).strictMono.monotone (Fin.mk_le_mk.mpr ha)).trans_lt hlt
      · exact (s.orderEmbOfFin hs).strictMono (Fin.mk_lt_mk.mpr (by omega))
    · exact absurd (hab'.le.trans hb) ha
    · by_cases ha1 : a.1 = j.1 + 1 <;> by_cases hb1 : b.1 = j.1 + 1 <;>
        simp only [ha1, hb1, ↓reduceIte]
      · exfalso; omega
      · have hlt_j : j < (⟨b.1 - 1, by omega⟩ : Fin k) := Fin.mk_lt_mk.mpr (by omega)
        rw [hagree ⟨b.1 - 1, by omega⟩ hlt_j.ne']; exact (t.orderEmbOfFin ht).strictMono hlt_j
      · exfalso; omega
      · exact (s.orderEmbOfFin hs).strictMono (Fin.mk_lt_mk.mpr (by omega))
  let u := Finset.univ.image e; have hu : u.card = k + 1 := card_image_univ_of_strictMono he_mono
  have hu_emb := orderEmbOfFin_image_univ_apply he_mono hu
  have hcard : ∀ {a : Fin (k + 1)} {r : Finset ℕ}, r.card = k →
      ((Finset.univ.erase a).image (u.orderEmbOfFin hu)).card ≥ r.card := fun {a r} hr ↦ by
    rw [Finset.card_image_of_injective _ (u.orderEmbOfFin hu).injective,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, hr]; simp
  refine ⟨u, hu, Finset.eq_of_subset_of_card_le ?_ (hcard hs),
      Finset.eq_of_subset_of_card_le ?_ (hcard ht)⟩
  · rintro _ hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; rw [hu_emb a]
    have hane : a.1 ≠ j.1 + 1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ha)
    dsimp [e]; by_cases h1 : a.1 ≤ j.1
    · simp only [h1, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem s hs _
    · simp only [h1, ↓reduceDIte, hane, ↓reduceIte]; exact Finset.orderEmbOfFin_mem s hs _
  · rintro _ hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; rw [hu_emb a]
    have hane : a.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ha)
    dsimp [e]; by_cases h1 : a.1 ≤ j.1
    · simp only [h1, ↓reduceDIte]; rw [hagree _ (Fin.ne_of_val_ne hane)]
      exact Finset.orderEmbOfFin_mem t ht _
    · by_cases h2 : a.1 = j.1 + 1
      · simp only [h2, Nat.not_succ_le_self, ↓reduceDIte, ↓reduceIte]
        exact Finset.orderEmbOfFin_mem t ht j
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
        rw [hagree _ (Fin.ne_of_val_ne (show (a.1 - 1 : ℕ) ≠ j.1 by omega))]
        exact Finset.orderEmbOfFin_mem t ht _

private def canonicalTestSet (k : ℕ) (o : Option (Fin k)) : Finset ℕ :=
  Finset.univ.image fun i : Fin k ↦ if some i = o then 2 * i.1 + 1 else 2 * i.1

private lemma canonicalTestSet_strictMono (k : ℕ) (o : Option (Fin k)) :
    StrictMono (fun i : Fin k ↦ if some i = o then 2 * i.1 + 1 else 2 * i.1) := fun a b hab ↦ by
  have : a.1 < b.1 := hab; dsimp only; split_ifs <;> omega

private lemma canonicalTestSet_card (k : ℕ) (o : Option (Fin k)) :
    (canonicalTestSet k o).card = k :=
  card_image_univ_of_strictMono (canonicalTestSet_strictMono k o)

private lemma canonicalTestSet_apply (k : ℕ) (o : Option (Fin k)) (i : Fin k) :
    (canonicalTestSet k o).orderEmbOfFin (canonicalTestSet_card k o) i =
      if some i = o then 2 * i.1 + 1 else 2 * i.1 :=
  orderEmbOfFin_image_univ_apply (canonicalTestSet_strictMono k o) (canonicalTestSet_card k o) i

private lemma OrderTypeEqInv.single_coord_eq_testSet {α : Type*} {k : ℕ} (hk : 0 < k)
    {ψ : Finset ℕ → α} (hψ : OrderTypeEqInv k ψ) (j : Fin k) {u v : Finset ℕ}
    (hu : u.card = k) (hv : v.card = k)
    (hagree : ∀ i : Fin k, i ≠ j → u.orderEmbOfFin hu i = v.orderEmbOfFin hv i)
    (hlt : u.orderEmbOfFin hu j < v.orderEmbOfFin hv j) :
    ψ (canonicalTestSet k none) = ψ (canonicalTestSet k (some j)) ↔ ψ u = ψ v := by
  obtain ⟨w₀, hw₀, hw₀₁, hw₀₂⟩ := single_coord_pattern j (canonicalTestSet_card k none)
    (canonicalTestSet_card k (some j)) (fun i hij ↦ by simp [canonicalTestSet_apply, hij])
    (by simp [canonicalTestSet_apply])
  obtain ⟨w, hw, hw₁, hw₂⟩ := single_coord_pattern j hu hv hagree hlt
  let J₁ : Finset (Fin (k + 1)) := Finset.univ.erase ⟨j.1 + 1, by omega⟩
  let J₂ : Finset (Fin (k + 1)) := Finset.univ.erase ⟨j.1, by omega⟩
  have hJ : ∀ {J : Finset (Fin (k + 1))} {r}, J.image (w₀.orderEmbOfFin hw₀) = r → r.card = k →
      J.card = k := fun hJr hr ↦ by
    rw [← Finset.card_image_of_injective _ (w₀.orderEmbOfFin hw₀).injective, hJr, hr]
  have hinv := hψ (by omega : k + 1 ≤ 2 * k) hw₀ hw J₁ J₂
    (hJ hw₀₁ (canonicalTestSet_card k none)) (hJ hw₀₂ (canonicalTestSet_card k (some j)))
  rwa [hw₀₁, hw₀₂, hw₁, hw₂] at hinv

private lemma orderTypeEqInv_eq_of_agree_off {α : Type*} {k : ℕ} (hk : 0 < k)
    {ψ : Finset ℕ → α} (hψ : OrderTypeEqInv k ψ) {j : Fin k}
    (hbase : ψ (canonicalTestSet k none) = ψ (canonicalTestSet k (some j)))
    {u v : Finset ℕ} (hu : u.card = k) (hv : v.card = k)
    (hdiff : ∀ i : Fin k, i ≠ j → u.orderEmbOfFin hu i = v.orderEmbOfFin hv i) : ψ u = ψ v := by
  rcases lt_trichotomy (u.orderEmbOfFin hu j) (v.orderEmbOfFin hv j) with hlt | heq | hgt
  · exact (hψ.single_coord_eq_testSet hk j hu hv hdiff hlt).mp hbase
  · congr 1; rw [← Finset.image_orderEmbOfFin_univ u hu, ← Finset.image_orderEmbOfFin_univ v hv]
    congr 1; exact funext fun i ↦ if hij : i = j then hij ▸ heq else hdiff i hij
  · exact ((hψ.single_coord_eq_testSet hk j hv hu (fun i hi ↦ (hdiff i hi).symm) hgt).mp hbase).symm

private lemma orderTypeEqInv_necessity {α : Type*} {k : ℕ} (hk : 0 < k)
    {ψ : Finset ℕ → α} (hψ : OrderTypeEqInv k ψ) (I : Finset (Fin k))
    (hI : ∀ j : Fin k, j ∉ I ↔ ψ (canonicalTestSet k none) = ψ (canonicalTestSet k (some j))) :
    ∀ (n : ℕ) (s₀ t₀ : Finset ℕ) (hs₀ : s₀.card = k) (ht₀ : t₀.card = k),
      ψ s₀ = ψ t₀ → ∀ j : Fin k, j.1 < n →
        s₀.orderEmbOfFin hs₀ j ≠ t₀.orderEmbOfFin ht₀ j → j ∉ I := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    intro s₀ t₀ hs₀ ht₀ hψ₀ j hjn hne hjI
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn) with hlt | hjeq
    · exact ih s₀ t₀ hs₀ ht₀ hψ₀ j hlt hne hjI
    · have step : ∀ (u v : Finset ℕ) (hu : u.card = k) (hv : v.card = k),
          ψ u = ψ v → u.orderEmbOfFin hu j < v.orderEmbOfFin hv j → False :=
        fun u v hu hv hψuv huvlt ↦ by
        have hf2 : ∀ r : Finset ℕ, ∀ x ∈ r, ∀ y ∈ r, x < y → 2 * x < 2 * y :=
          fun _ _ _ _ _ hxy ↦ Nat.mul_lt_mul_of_pos_left hxy (by decide)
        let u₂ := u.image (2 * ·); let v₂ := v.image (2 * ·)
        have hu₂ : u₂.card = k := (card_image_of_strictMonoOn (hf2 u)).trans hu
        have hv₂ : v₂.card = k := (card_image_of_strictMonoOn (hf2 v)).trans hv
        have hψ₂ : ψ u₂ = ψ v₂ := (hψ.image_eq_iff_of_strictMonoOn hu hv (hf2 (u ∪ v))).mp hψuv
        let x := u₂.orderEmbOfFin hu₂ j
        have hx_lt : x < v₂.orderEmbOfFin hv₂ j := by
          dsimp [x]; rw [orderEmbOfFin_image_of_strictMonoOn hu (hf2 u) hu₂ j,
            orderEmbOfFin_image_of_strictMonoOn hv (hf2 v) hv₂ j]
          exact Nat.mul_lt_mul_of_pos_left huvlt (by decide)
        let g1 : ℕ → ℕ := fun z ↦ if z = x then x + 1 else z
        have hg1 : ∀ a ∈ u₂ ∪ v₂, ∀ b ∈ u₂ ∪ v₂, a < b → g1 a < g1 b := fun a ha b hb hab ↦ by
          have em : ∀ z ∈ u₂ ∪ v₂, z % 2 = 0 := fun z hz ↦ by
            rcases Finset.mem_union.mp hz with h | h <;>
              rcases Finset.mem_image.mp h with ⟨w, -, rfl⟩ <;> exact Nat.mul_mod_right 2 w
          have := em a ha; have := em b hb; dsimp [g1]; split_ifs <;> omega
        have hg1_on : ∀ r ⊆ u₂ ∪ v₂, ∀ a ∈ r, ∀ b ∈ r, a < b → g1 a < g1 b :=
          fun _ hr a ha b hb ↦ hg1 a (hr ha) b (hr hb)
        let u' := u₂.image g1; let v' := v₂.image g1
        have hu' : u'.card = k :=
          (card_image_of_strictMonoOn (hg1_on u₂ Finset.subset_union_left)).trans hu₂
        have hv' : v'.card = k :=
          (card_image_of_strictMonoOn (hg1_on v₂ Finset.subset_union_right)).trans hv₂
        have hψ' : ψ u' = ψ v' := (hψ.image_eq_iff_of_strictMonoOn hu₂ hv₂ hg1).mp hψ₂
        have h_agree : ∀ (r : Finset ℕ) (hr : r.card = k) (hr' : (r.image g1).card = k)
            (hr_on : ∀ a ∈ r, ∀ b ∈ r, a < b → g1 a < g1 b) {p : Fin k}, r.orderEmbOfFin hr p = x →
            ∀ i ≠ p, r.orderEmbOfFin hr i = (r.image g1).orderEmbOfFin hr' i :=
          fun r hr hr' hr_on p hp i hip ↦ by
            rw [orderEmbOfFin_image_of_strictMonoOn hr hr_on hr' i]
            have hne : r.orderEmbOfFin hr i ≠ x :=
              fun h ↦ hip ((r.orderEmbOfFin hr).injective (h.trans hp.symm))
            simp [g1, hne]
        have hu_lt : u₂.orderEmbOfFin hu₂ j < u'.orderEmbOfFin hu' j := by
          rw [orderEmbOfFin_image_of_strictMonoOn hu₂ (hg1_on u₂ Finset.subset_union_left) hu' j]
          simp [g1, x]
        have hv_eq : ψ v₂ = ψ v' := by
          by_cases hxv : x ∈ v₂
          · obtain ⟨m, hm⟩ := Set.mem_range.mp
              ((Finset.range_orderEmbOfFin v₂ hv₂).ge (Finset.mem_coe.mpr hxv))
            have hmj : m.1 < j.1 := (v₂.orderEmbOfFin hv₂).strictMono.lt_iff_lt.mp (hm.symm ▸ hx_lt)
            have hm_ne : u₂.orderEmbOfFin hu₂ m ≠ v₂.orderEmbOfFin hv₂ m :=
              ((u₂.orderEmbOfFin hu₂).strictMono (Fin.mk_lt_mk.mpr hmj)).trans_eq hm.symm |>.ne
            exact orderTypeEqInv_eq_of_agree_off hk hψ
              ((hI m).mp (ih u₂ v₂ hu₂ hv₂ hψ₂ m (hjeq ▸ hmj) hm_ne)) hv₂ hv'
              (h_agree v₂ hv₂ hv' (hg1_on v₂ Finset.subset_union_right) hm)
          · have hv'_eq : v' = v₂ := (Finset.image_congr fun z hz ↦ by
              have hne : z ≠ x := fun h ↦ hxv (h ▸ hz); simp [g1, hne]).trans Finset.image_id
            rw [hv'_eq]
        exact (hI j).mpr ((hψ.single_coord_eq_testSet hk j hu₂ hu'
          (h_agree u₂ hu₂ hu' (hg1_on u₂ Finset.subset_union_left) rfl) hu_lt).mpr
          (hψ₂.trans (hv_eq.trans hψ'.symm))) hjI
      rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [step s₀ t₀ hs₀ ht₀ hψ₀ hlt, step t₀ s₀ ht₀ hs₀ hψ₀.symm hgt]

private lemma exists_strictMono_update_of_ne {k : ℕ} {u v : Fin k → ℕ}
    (hu : StrictMono u) (hv : StrictMono v) (hne : u ≠ v) :
    ∃ j : Fin k, u j ≠ v j ∧ StrictMono (Function.update u j (v j)) := by
  have upd_mono : ∀ j, (∀ a < j, u a < v j) → (∀ b, j < b → v j < u b) →
      StrictMono (Function.update u j (v j)) := fun j hlo hhi a b hab ↦ by
    by_cases ha : a = j
    · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']; exact hhi b hab
    · by_cases hb : b = j
      · subst hb; rw [Function.update_self, Function.update_of_ne ha]; exact hlo a hab
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hu hab
  let Dlt := Finset.univ.filter fun i : Fin k ↦ u i < v i
  by_cases hDlt : Dlt.Nonempty
  · let j := Dlt.max' hDlt; have hj_lt : u j < v j := (Finset.mem_filter.mp (Dlt.max'_mem hDlt)).2
    refine ⟨j, hj_lt.ne, upd_mono j (fun a ha ↦ (hu ha).trans hj_lt) fun b hb ↦ by
      by_contra! hle; exact not_le_of_gt hb (Dlt.le_max' b
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle.trans_lt (hv hb)⟩))⟩
  · let Dgt := Finset.univ.filter fun i : Fin k ↦ v i < u i
    have hDgt : Dgt.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ i, u i ≠ v i := by by_contra! h; exact hne (funext h)
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩ hDlt
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩⟩
    let j := Dgt.min' hDgt; have hj_lt : v j < u j := (Finset.mem_filter.mp (Dgt.min'_mem hDgt)).2
    refine ⟨j, hj_lt.ne', upd_mono j (fun a ha ↦ by
      by_contra! hle; exact not_le_of_gt ha (Dgt.min'_le a
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hv ha).trans_le hle⟩)))
      fun b hb ↦ hj_lt.trans (hu hb)⟩

private lemma isCanonicalOn_of_orderTypeEqInv {α : Type*} {k : ℕ} (hk : 0 < k)
    {ψ : Finset ℕ → α} (hψ : OrderTypeEqInv k ψ) :
    ∃ I : Finset (Fin k), IsCanonicalOn k ψ Set.univ I := by
  classical
  let I : Finset (Fin k) :=
    Finset.univ.filter fun j ↦ ψ (canonicalTestSet k none) ≠ ψ (canonicalTestSet k (some j))
  have hI : ∀ j, j ∉ I ↔ ψ (canonicalTestSet k none) = ψ (canonicalTestSet k (some j)) := fun _ ↦
    by simp [I]
  refine ⟨I, fun s t hs ht _ _ ↦ ⟨fun hst i hiI ↦ ?_, fun hagree ↦ ?_⟩⟩
  · by_contra hne; exact orderTypeEqInv_necessity hk hψ I hI k s t hs ht hst i i.2 hne hiI
  · have htuple : ∀ (n : ℕ) (u v : Fin k → ℕ), StrictMono u → StrictMono v →
        (Finset.univ.filter fun i ↦ u i ≠ v i).card = n → (∀ i ∈ I, u i = v i) →
        ψ (Finset.univ.image u) = ψ (Finset.univ.image v) := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v hu hv hn hagreeI
        let D := Finset.univ.filter fun i : Fin k ↦ u i ≠ v i
        by_cases huv : u = v
        · subst huv; rfl
        · obtain ⟨j, hjne, hu'_mono⟩ := exists_strictMono_update_of_ne hu hv huv
          let u' := Function.update u j (v j)
          have hsu := card_image_univ_of_strictMono hu
          have hsu' := card_image_univ_of_strictMono hu'_mono
          have hψ_uu' : ψ (Finset.univ.image u) = ψ (Finset.univ.image u') :=
            orderTypeEqInv_eq_of_agree_off hk hψ ((hI j).mp (fun hj ↦ hjne (hagreeI j hj)))
              hsu hsu' fun i hij ↦ by
                rw [orderEmbOfFin_image_univ_apply hu hsu i,
                  orderEmbOfFin_image_univ_apply hu'_mono hsu' i]
                exact (Function.update_of_ne hij (v j) u).symm
          let D' := Finset.univ.filter fun i : Fin k ↦ u' i ≠ v i
          have hD'_eq : D' = D.erase j := by
            ext i; simp only [D', D, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hij : i = j <;> simp [u', hij]
          have hagreeI' : ∀ i ∈ I, u' i = v i := fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simp [u']
            · simpa [u', hij] using hagreeI i hi
          have hm_lt : D'.card < n := by
            rw [hD'_eq, ← hn]
            exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)
          exact hψ_uu'.trans (ih D'.card hm_lt u' v hu'_mono hv rfl hagreeI')
    have heq := htuple _ (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)
      (s.orderEmbOfFin hs).strictMono (t.orderEmbOfFin ht).strictMono rfl hagree
    rwa [Finset.image_orderEmbOfFin_univ s hs, Finset.image_orderEmbOfFin_univ t ht] at heq

/-- **Erdős–Rado Canonical Ramsey Theorem**: for every type `α`, arity `k : ℕ`, infinite set
`A : Set ℕ`, and coloring `φ : Finset ℕ → α`, there exist an infinite subset `M ⊆ A` and an index
set `I : Finset (Fin k)` such that `IsCanonicalOn k φ M I`. -/
public theorem exists_infinite_isCanonicalOn {α : Type*} {k : ℕ} {A : Set ℕ} (hA : A.Infinite)
    (φ : Finset ℕ → α) :
    ∃ M ⊆ A, M.Infinite ∧ ∃ I : Finset (Fin k), IsCanonicalOn k φ M I := by
  by_cases hk : k = 0
  · subst hk; exact ⟨A, Set.Subset.rfl, hA, ∅, isCanonicalOn_zero φ A ∅⟩
  let e : ℕ → ℕ := Nat.nth (· ∈ A); have he : StrictMono e := Nat.nth_strictMono hA
  let φA : Finset ℕ → α := fun s ↦ φ (s.image e)
  obtain ⟨g, hg, hψ⟩ := exists_strictMono_orderTypeEqInv k φA
  obtain ⟨I, hI⟩ := isCanonicalOn_of_orderTypeEqInv (Nat.pos_of_ne_zero hk) hψ
  have h1 : IsCanonicalOn k φA (Set.range g) I := by
    simpa only [Set.image_univ] using hI.comp_image_of_strictMono hg
  refine ⟨Set.range (e ∘ g), ?_, Set.infinite_range_of_injective (he.comp hg).injective, I, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact Nat.nth_mem_of_infinite hA (g n)
  · simpa only [Set.range_comp] using IsCanonicalOn.comp_image_of_strictMono he h1

end ErdosRado

/-! ### 3. Subtype Variants and Finite-Range Ramsey Corollaries -/

section VariantsAndCorollaries

/-- **Erdős–Rado Canonical Ramsey Theorem (Restricted Subtype Form)**: variant for colorings
`φ : {s : Finset ℕ // (s : Set ℕ) ⊆ A ∧ s.card = k} → α`. -/
public theorem exists_infinite_isCanonicalOn_subtype {α : Type*} {k : ℕ} {A : Set ℕ}
    (hA : A.Infinite) (φ : {s : Finset ℕ // (s : Set ℕ) ⊆ A ∧ s.card = k} → α) :
    ∃ M, ∃ hMA : M ⊆ A, M.Infinite ∧ ∃ I : Finset (Fin k),
      ∀ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k)
        (hsM : (s : Set ℕ) ⊆ M) (htM : (t : Set ℕ) ⊆ M),
        φ ⟨s, hsM.trans hMA, hs⟩ = φ ⟨t, htM.trans hMA, ht⟩ ↔
          ∀ i ∈ I, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  classical
  let φ' : Finset ℕ → Option α :=
    fun s ↦ if h : (s : Set ℕ) ⊆ A ∧ s.card = k then some (φ ⟨s, h⟩) else none
  obtain ⟨M, hMA, hM_inf, I, hM_can⟩ := exists_infinite_isCanonicalOn hA φ'
  exact ⟨M, hMA, hM_inf, I, fun s t hs ht hsM htM ↦ by
    simpa only [φ', hs, ht, hsM.trans hMA, htM.trans hMA, and_self, ↓reduceDIte,
      Option.some.injEq] using hM_can.apply_eq_iff hs ht hsM htM⟩

/-- **Erdős–Rado Canonical Ramsey Theorem (`k`-Subset Subtype Form)**: variant for colorings
`φ : {s : Finset ℕ // s.card = k} → α`. -/
public theorem exists_infinite_isCanonicalOn_subtype_card {α : Type*} {k : ℕ} {A : Set ℕ}
    (hA : A.Infinite) (φ : {s : Finset ℕ // s.card = k} → α) :
    ∃ M ⊆ A, M.Infinite ∧ ∃ I : Finset (Fin k),
      ∀ (s t : Finset ℕ) (hs : s.card = k) (ht : t.card = k),
        (s : Set ℕ) ⊆ M → (t : Set ℕ) ⊆ M →
          (φ ⟨s, hs⟩ = φ ⟨t, ht⟩ ↔ ∀ i ∈ I, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i) := by
  classical
  let φ' : Finset ℕ → Option α := fun s ↦ if h : s.card = k then some (φ ⟨s, h⟩) else none
  obtain ⟨M, hMA, hM_inf, I, hM_can⟩ := exists_infinite_isCanonicalOn hA φ'
  exact ⟨M, hMA, hM_inf, I, fun s t hs ht hsM htM ↦ by
    simpa only [φ', hs, ht, ↓reduceDIte, Option.some.injEq] using
      hM_can.apply_eq_iff hs ht hsM htM⟩

/-- If `M` is infinite, `IsCanonicalOn k φ M I`, and `φ` takes finitely many values on
`k`-element subsets of `M`, then `I = ∅`. -/
public theorem IsCanonicalOn.eq_empty_of_finite_image {α : Type*} {k : ℕ} {φ : Finset ℕ → α}
    {M : Set ℕ} {I : Finset (Fin k)} (hM : M.Infinite) (hcan : IsCanonicalOn k φ M I)
    (hfin : (φ '' {s : Finset ℕ | (s : Set ℕ) ⊆ M ∧ s.card = k}).Finite) : I = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i₀ hi₀
  let e := Nat.nth (· ∈ M); have he := Nat.nth_strictMono hM
  let fn (n : ℕ) (j : Fin k) : ℕ := if j.1 < i₀.1 then e j.1 else e (j.1 + n)
  have hfn : ∀ n, StrictMono (fn n) := fun _ _ _ _ ↦ by
    dsimp [fn]; split_ifs <;> exact he (by omega)
  let sn n := Finset.univ.image (fn n)
  have hc : ∀ n, (sn n).card = k := fun n ↦ card_image_univ_of_strictMono (hfn n)
  have hs : ∀ n, (sn n : Set ℕ) ⊆ M := fun n _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨_, -, rfl⟩
    dsimp [fn]; split_ifs <;> exact Nat.nth_mem_of_infinite hM _
  have hinj : Function.Injective (fun n ↦ φ (sn n)) := fun m n hmn ↦ by
    have h := (hcan.apply_eq_iff (hc m) (hc n) (hs m) (hs n)).mp hmn i₀ hi₀
    rw [orderEmbOfFin_image_univ_apply (hfn m) (hc m) i₀,
      orderEmbOfFin_image_univ_apply (hfn n) (hc n) i₀] at h
    dsimp [fn] at h; simp only [lt_irrefl, ↓reduceIte] at h
    exact Nat.add_left_cancel (he.injective h)
  exact (Set.infinite_range_of_injective hinj)
    (hfin.subset fun _ ⟨n, hn⟩ ↦ hn ▸ ⟨sn n, ⟨hs n, hc n⟩, rfl⟩)

/-- **Finite-Image Ramsey Corollary**: if `φ` takes finitely many values on `[A]^k`, then `A`
contains an infinite `∅`-canonical (monochromatic) subset. -/
public theorem exists_infinite_isCanonicalOn_empty_of_finite_image {α : Type*} {k : ℕ}
    {A : Set ℕ} (hA : A.Infinite) (φ : Finset ℕ → α)
    (hfin : (φ '' {s : Finset ℕ | (s : Set ℕ) ⊆ A ∧ s.card = k}).Finite) :
    ∃ M ⊆ A, M.Infinite ∧ IsCanonicalOn k φ M ∅ := by
  obtain ⟨M, hMA, hM_inf, I, hcan⟩ := exists_infinite_isCanonicalOn hA φ
  exact ⟨M, hMA, hM_inf, hcan.eq_empty_of_finite_image hM_inf
    (hfin.subset (Set.image_mono fun _ ⟨hM, h⟩ ↦ ⟨hM.trans hMA, h⟩)) ▸ hcan⟩

/-- **Finite-Range Ramsey Corollary**: if `(Set.range φ).Finite`, then every infinite `A : Set ℕ`
contains an infinite subset `M ⊆ A` with `IsCanonicalOn k φ M ∅`. -/
public theorem exists_infinite_isCanonicalOn_empty_of_finite_range {α : Type*} {k : ℕ}
    {A : Set ℕ} (hA : A.Infinite) (φ : Finset ℕ → α) (hfin : (Set.range φ).Finite) :
    ∃ M ⊆ A, M.Infinite ∧ IsCanonicalOn k φ M ∅ :=
  exists_infinite_isCanonicalOn_empty_of_finite_image hA φ
    (hfin.subset (Set.image_subset_range _ _))

end VariantsAndCorollaries

/-! ### 4. Concrete `[ℕ]^2` Witnesses Realizing All Four Canonical Patterns -/

section Witnesses

/-- **Minimum Witness (`I = {0}`)**: on `[ℕ]^2`, the minimum-element coloring realizes `{0}` on
`Set.univ`. -/
public theorem isCanonicalOn_two_min_univ :
    IsCanonicalOn 2 (fun s : Finset ℕ ↦ if h : s.Nonempty then s.min' h else 0) Set.univ {0} :=
  fun s t hs ht _ _ ↦ by
    dsimp only; simp only [Finset.card_pos.mp (by omega : 0 < s.card), ↓reduceDIte,
      Finset.card_pos.mp (by omega : 0 < t.card), ← Finset.orderEmbOfFin_zero hs (by decide),
      ← Finset.orderEmbOfFin_zero ht (by decide), Finset.mem_singleton, forall_eq]; rfl

/-- **Maximum Witness (`I = {1}`)**: on `[ℕ]^2`, the maximum-element coloring realizes `{1}` on
`Set.univ`. -/
public theorem isCanonicalOn_two_max_univ :
    IsCanonicalOn 2 (fun s : Finset ℕ ↦ if h : s.Nonempty then s.max' h else 0) Set.univ {1} :=
  fun s t hs ht _ _ ↦ by
    dsimp only; simp only [Finset.card_pos.mp (by omega : 0 < s.card), ↓reduceDIte,
      Finset.card_pos.mp (by omega : 0 < t.card), ← Finset.orderEmbOfFin_last hs (by decide),
      ← Finset.orderEmbOfFin_last ht (by decide), Finset.mem_singleton, forall_eq]; rfl

private lemma orderEmbOfFin_pair {a b : ℕ} (hab : a < b) (h : ({a, b} : Finset ℕ).card = 2) :
    ({a, b} : Finset ℕ).orderEmbOfFin h 0 = a ∧ ({a, b} : Finset ℕ).orderEmbOfFin h 1 = b :=
  ⟨by change ({a, b} : Finset ℕ).orderEmbOfFin h ⟨0, by decide⟩ = a
      rw [Finset.orderEmbOfFin_zero h (by decide), Finset.min'_insert a {b} ⟨b, by simp⟩]
      simp [hab.le],
   by change ({a, b} : Finset ℕ).orderEmbOfFin h ⟨2 - 1, by decide⟩ = b
      rw [Finset.orderEmbOfFin_last h (by decide), Finset.max'_insert a {b} ⟨b, by simp⟩]
      simp [hab.le]⟩

private lemma eq_pair_orderEmbOfFin {s : Finset ℕ} (hs : s.card = 2) :
    s = {s.orderEmbOfFin hs 0, s.orderEmbOfFin hs 1} := Finset.eq_of_subset_of_card_le
  (fun _ hx ↦ by
    rcases Set.mem_range.mp ((Finset.range_orderEmbOfFin s hs).ge (Finset.mem_coe.mpr hx))
      with ⟨⟨_ | _ | _, _⟩, rfl⟩ <;> [simp; simp; omega])
  (by rw [Finset.card_pair ((s.orderEmbOfFin hs).strictMono (by decide)).ne, hs])

private lemma pow_two_pair_inj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hcancel : ∀ {x y z w : ℕ}, x < y → z < w → x < z → 2 ^ x + 2 ^ y = 2 ^ z + 2 ^ w → False :=
    fun {x y z w} hxy hzw hxz h ↦ by
      have h1 : 2 ^ x * (1 + 2 ^ (y - x)) = 2 ^ x * (2 ^ (z - x) + 2 ^ (w - x)) := by
        rw [mul_add, mul_one, mul_add, ← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hxy.le,
          Nat.add_sub_of_le hxz.le, Nat.add_sub_of_le (hxz.trans hzw).le]; exact h
      have hpow : ∀ n, 1 ≤ n → (2 ^ n) % 2 = 0 := fun n hn ↦ by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [hm, pow_succ]; omega
      have hm := congrArg (· % 2) (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1)
      simp [Nat.add_mod, hpow _ (by omega : 1 ≤ y - x), hpow _ (by omega : 1 ≤ z - x),
        hpow _ (by omega : 1 ≤ w - x)] at hm
  rcases lt_trichotomy a c with h | rfl | h
  · exact absurd heq (hcancel hab hcd h)
  · exact ⟨rfl, Nat.pow_right_injective (by decide) (Nat.add_left_cancel heq)⟩
  · exact absurd heq.symm (hcancel hcd hab h)

/-- **Injective / Sum Witness (`I = {0, 1}`)**: on the infinite set `Set.range (2 ^ · : ℕ → ℕ)`,
the subset-sum coloring `s ↦ ∑ x ∈ s, x` realizes `I = {0, 1}`. -/
public theorem isCanonicalOn_two_sum_pow_two :
    IsCanonicalOn 2 (fun s : Finset ℕ ↦ ∑ x ∈ s, x) (Set.range (fun n : ℕ ↦ 2 ^ n)) {0, 1} := by
  have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [huniv, isCanonicalOn_univ_iff]; intro s t hs ht hsM htM
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have pair_pow : ∀ {r : Finset ℕ} (hr : r.card = 2), (r : Set ℕ) ⊆ Set.range (2 ^ ·) →
      ∃ a b : ℕ, a < b ∧ r = {2 ^ a, 2 ^ b} ∧ ∑ x ∈ r, x = 2 ^ a + 2 ^ b := fun {r} hr hrM ↦ by
    obtain ⟨a, ha⟩ := hrM (Finset.orderEmbOfFin_mem r hr 0)
    obtain ⟨b, hb⟩ := hrM (Finset.orderEmbOfFin_mem r hr 1); dsimp only at ha hb
    have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [ha, hb]; exact (r.orderEmbOfFin hr).strictMono (by decide))
    refine ⟨a, b, hab, by rw [eq_pair_orderEmbOfFin hr, ha, hb], ?_⟩
    conv_lhs => rw [eq_pair_orderEmbOfFin hr]
    rw [Finset.sum_pair ((r.orderEmbOfFin hr).strictMono (by decide)).ne, ha, hb]
  obtain ⟨a, b, hab, hsr, hss⟩ := pair_pow hs hsM; obtain ⟨c, d, hcd, htr, hts⟩ := pair_pow ht htM
  obtain ⟨rfl, rfl⟩ := pow_two_pair_inj hab hcd (hss.symm.trans (heq.trans hts)); rw [hsr, htr]

/-- The subset-sum coloring on `[ℕ]^2` is not canonical on all of `Set.univ`, showing that
restriction to an infinite subset such as `Set.range (2 ^ ·)` is genuinely necessary. -/
public theorem not_isCanonicalOn_two_sum_univ :
    ∀ I : Finset (Fin 2), ¬ IsCanonicalOn 2 (fun s : Finset ℕ ↦ ∑ x ∈ s, x) Set.univ I := by
  intro I hI
  have h03 : ({0, 3} : Finset ℕ).card = 2 := by decide
  have h12 : ({1, 2} : Finset ℕ).card = 2 := by decide
  have hfor := (hI.apply_eq_iff h03 h12 (Set.subset_univ _) (Set.subset_univ _)).mp
    (by decide : ∑ x ∈ ({0, 3} : Finset ℕ), x = ∑ x ∈ ({1, 2} : Finset ℕ), x)
  have h0_not : (0 : Fin 2) ∉ I := fun h0 ↦ by
    have h := hfor 0 h0
    rw [(orderEmbOfFin_pair (by decide) h03).1, (orderEmbOfFin_pair (by decide) h12).1] at h; omega
  have h1_not : (1 : Fin 2) ∉ I := fun h1 ↦ by
    have h := hfor 1 h1
    rw [(orderEmbOfFin_pair (by decide) h03).2, (orderEmbOfFin_pair (by decide) h12).2] at h; omega
  have hI_empty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ by
    rcases i with ⟨_ | _ | _, _⟩ <;> [exact h0_not; exact h1_not; omega]
  subst hI_empty
  exact absurd ((isCanonicalOn_empty_iff.mp hI) {0, 1} {0, 2} (by decide) (by decide)
    (Set.subset_univ _) (Set.subset_univ _)) (by decide)

/-- On any infinite set `M : Set ℕ` where `s ↦ ∑ x ∈ s, x` is canonical at arity `2`, the
canonical index set is forced to be `{0, 1}`. -/
public theorem eq_of_isCanonicalOn_two_sum {M : Set ℕ} {I : Finset (Fin 2)} (hM : M.Infinite)
    (hcan : IsCanonicalOn 2 (fun s : Finset ℕ ↦ ∑ x ∈ s, x) M I) : I = {0, 1} := by
  let e := Nat.nth (· ∈ M); have he : StrictMono e := Nat.nth_strictMono hM
  have pair_sub : ∀ {i j : ℕ}, (({e i, e j} : Finset ℕ) : Set ℕ) ⊆ M := fun {i j} _ hx ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | h
    · exact Nat.nth_mem_of_infinite hM i
    · rw [Finset.mem_singleton.mp h]; exact Nat.nth_mem_of_infinite hM j
  have pair_sum : ∀ {a b c d : ℕ} (hab : a < b) (hcd : c < d),
      (∀ i ∈ I, ({e a, e b} : Finset ℕ).orderEmbOfFin (Finset.card_pair (he hab).ne) i =
        ({e c, e d} : Finset ℕ).orderEmbOfFin (Finset.card_pair (he hcd).ne) i) →
      e a + e b ≠ e c + e d → False := fun hab hcd hagree hne ↦ hne (by
    have hsum := (hcan.apply_eq_iff (Finset.card_pair (he hab).ne) (Finset.card_pair (he hcd).ne)
      pair_sub pair_sub).mpr hagree
    rwa [Finset.sum_pair (he hab).ne, Finset.sum_pair (he hcd).ne] at hsum)
  have h0_mem : 0 ∈ I := by
    by_contra h0; refine pair_sum (by decide : 0 < 2) (by decide : 1 < 2) (fun i hi ↦ ?_)
      fun h ↦ (he (by decide : 0 < 1)).ne (Nat.add_right_cancel h)
    rcases i with ⟨_ | _ | _, _⟩ <;> [exact absurd hi h0;
      exact (orderEmbOfFin_pair (he (by decide : 0 < 2)) _).2.trans
        (orderEmbOfFin_pair (he (by decide : 1 < 2)) _).2.symm; omega]
  have h1_mem : 1 ∈ I := by
    by_contra h1; refine pair_sum (by decide : 0 < 1) (by decide : 0 < 2) (fun i hi ↦ ?_)
      fun h ↦ (he (by decide : 1 < 2)).ne (Nat.add_left_cancel h)
    rcases i with ⟨_ | _ | _, _⟩ <;> [exact (orderEmbOfFin_pair (he (by decide : 0 < 1)) _).1.trans
      (orderEmbOfFin_pair (he (by decide : 0 < 2)) _).1.symm; exact absurd hi h1; omega]
  ext i; rcases i with ⟨_ | _ | _, _⟩ <;> [simp [h0_mem]; simp [h1_mem]; omega]

/-- **Constant Witness (`I = ∅`)**: on `[ℕ]^2`, any constant coloring realizes `∅` on
`Set.univ`. -/
public theorem isCanonicalOn_two_const_univ :
    IsCanonicalOn 2 (fun _ : Finset ℕ ↦ (0 : ℕ)) Set.univ ∅ :=
  isCanonicalOn_empty_iff.mpr fun _ _ _ _ _ _ ↦ rfl

end Witnesses

end Finset
