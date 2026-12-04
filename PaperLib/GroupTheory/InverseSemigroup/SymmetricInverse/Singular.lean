module

public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid

/-!
# The Singular Symmetric Inverse Semigroup $\mathrm{Sing}(\mathcal{I}_n)$ and East's Presentation

This module formalizes the singular ideal
$\mathrm{Sing}(\mathcal{I}_n) = \mathcal{I}_n \setminus \mathcal{S}_n$
(`PaperLib.SingularSymmetricInverse`) of non-bijective partial bijections on `Fin n`, East's
rank-$(n-1)$ near-identities $f_{i,j}$ (`PaperLib.SingularSymmetricInverse.fGen`), and East's
positive semigroup presentation $\langle X_S \mid R_S \rangle^+$ of $\mathrm{Sing}(\mathcal{I}_n)$
for $n \ge 2$.

## Main definitions

- `PaperLib.SingularSymmetricInverse`, `PaperLib.SingularSymmetricInverse.fGen`.
- `PaperLib.SingSymmInvGen`, `PaperLib.singSymmInvEval`, `PaperLib.SingSymmInvRel`,
  `PaperLib.singSymmInvRels`, `PaperLib.SingularSymmetricInverse.presentedMulEquiv`.

## Main results

- `PaperLib.SingularSymmetricInverse.not_isUnit_val`,
  `PaperLib.SingularSymmetricInverse.equivNotIsUnit`,
  `PaperLib.SingularSymmetricInverse.nontrivial_of_two_le`.
- `PaperLib.SingularSymmetricInverse.surjective_lift_singSymmInvEval`,
  `PaperLib.SingularSymmetricInverse.lift_singSymmInvEval_eq_iff`,
  `PaperLib.SingularSymmetricInverse.presentedSemigroup_nontrivial_of_two_le`,
  `PaperLib.SingularSymmetricInverse.of_singSymmInvRels_ne_of_ne`.

## References

- J. East, *A presentation of the singular part of the symmetric inverse monoid*, Comm. Algebra
  **34** (2006), 1671–1689, doi:10.1080/00927870500542689.
- S. L. Lipscomb, *Symmetric Inverse Semigroups*, Math. Surveys Monogr. 46, AMS, 1996,
  doi:10.1090/surv/046.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford Univ. Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib

/-! ### 1. Carrier and Algebraic API of `SingularSymmetricInverse` -/

/-- The singular ideal of $\mathcal{I}_n$, consisting of partial bijections with
$\mathrm{dom}(\alpha) \ne \mathrm{Fin}\,n$. -/
@[expose] def SingularSymmetricInverse (n : ℕ) : Type :=
  {α : SymmetricInverseMonoid n // α.dom ≠ Set.univ}

namespace SingularSymmetricInverse
section Basic
variable {n : ℕ}

/-- Underlying element of `SymmetricInverseMonoid n`. -/
@[expose] def val (α : SingularSymmetricInverse n) : SymmetricInverseMonoid n := Subtype.val α
lemma val_def (α : SingularSymmetricInverse n) : α.val = Subtype.val α := rfl

/-- The domain of any element of `SingularSymmetricInverse n` is a proper subset of `Fin n`. -/
lemma dom_val_ne_univ (α : SingularSymmetricInverse n) : α.val.dom ≠ Set.univ := α.2

/-- Extensionality for `SingularSymmetricInverse n` via the underlying partial bijection. -/
@[ext] theorem ext {α β : SingularSymmetricInverse n} (h : α.val = β.val) : α = β :=
  Subtype.ext h

/-- Injectivity of the inclusion `val : SingularSymmetricInverse n → SymmetricInverseMonoid n`. -/
theorem val_injective : Function.Injective (@val n) := fun _ _ ↦ ext

/-- Elements of `SingularSymmetricInverse n` are non-units in `SymmetricInverseMonoid n`. -/
theorem not_isUnit_val (α : SingularSymmetricInverse n) : ¬ IsUnit α.val :=
  SymmetricInverseMonoid.isUnit_iff_dom_eq_univ.not.mpr α.dom_val_ne_univ

/-- Closure of singular partial bijections under multiplication in `SymmetricInverseMonoid n`. -/
theorem mul_dom_ne_univ {α β : SymmetricInverseMonoid n}
    (h : α.dom ≠ Set.univ ∨ β.dom ≠ Set.univ) : (α * β).dom ≠ Set.univ := by
  rcases h with hα | hβ
  · exact fun hu ↦ hα (Set.eq_univ_of_univ_subset (hu ▸ α.dom_mul_subset β))
  · intro hu; classical
    have hxα (x : Fin n) : (α.toPEquiv x).isSome :=
      show x ∈ α.dom from α.dom_mul_subset β (hu ▸ Set.mem_univ x)
    let g : Fin n → {y : Fin n // y ∈ β.dom} := fun x ↦ ⟨(α.toPEquiv x).get (hxα x), by
      obtain ⟨z, hz⟩ := SymmetricInverseMonoid.mem_dom_iff.mp (hu ▸ Set.mem_univ x)
      obtain ⟨y, hyx, hyz⟩ := SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mp hz
      exact (Option.some.inj ((Option.some_get (hxα x)).trans hyx)) ▸
        SymmetricInverseMonoid.mem_dom_iff.mpr ⟨z, hyz⟩⟩
    have hinj : Function.Injective g := fun x₁ x₂ h12 ↦ by
      have hv : (α.toPEquiv x₁).get (hxα x₁) = (α.toPEquiv x₂).get (hxα x₂) :=
        congrArg Subtype.val h12
      exact α.toPEquiv.inj (hv ▸ Option.mem_def.mpr (Option.some_get _).symm)
        (Option.mem_def.mpr (Option.some_get _).symm)
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_compl.mpr hβ
    have := (Fintype.card_le_of_injective g hinj).trans_lt
      (Fintype.card_subtype_lt (p := (· ∈ β.dom)) (x := y₀) hy₀)
    omega

/-- Multiplication on `SingularSymmetricInverse n` inherited from `SymmetricInverseMonoid n`. -/
instance instMul : Mul (SingularSymmetricInverse n) :=
  ⟨fun α β ↦ ⟨α.val * β.val, mul_dom_ne_univ (.inl α.dom_val_ne_univ)⟩⟩
@[simp, grind =] lemma val_mul (α β : SingularSymmetricInverse n) :
    (α * β).val = α.val * β.val := rfl

/-- Semigroup structure on `SingularSymmetricInverse n`. -/
instance instSemigroup : Semigroup (SingularSymmetricInverse n) where
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)

/-- Decidable equality on `SingularSymmetricInverse n`. -/
instance instDecidableEq : DecidableEq (SingularSymmetricInverse n) := fun α β ↦
  decidable_of_iff (α.val = β.val) ⟨ext, congrArg val⟩

/-- Finite type structure on `SingularSymmetricInverse n`. -/
instance instFintype : Fintype (SingularSymmetricInverse n) :=
  Fintype.ofEquiv {α : SymmetricInverseMonoid n // ¬ ∀ x : Fin n, (α.toPEquiv x).isSome}
    ⟨fun α ↦ ⟨α.1, fun hu ↦ α.2 fun x ↦ (hu ▸ Set.mem_univ x : x ∈ α.1.dom)⟩,
      fun α ↦ ⟨α.val, fun hall ↦ α.dom_val_ne_univ (Set.eq_univ_of_forall hall)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence with `{α : SymmetricInverseMonoid n // ¬ IsUnit α}`. -/
@[expose] def equivNotIsUnit (n : ℕ) :
    SingularSymmetricInverse n ≃ {α : SymmetricInverseMonoid n // ¬ IsUnit α} where
  toFun α := ⟨α.val, α.not_isUnit_val⟩
  invFun α := ⟨α.1, SymmetricInverseMonoid.isUnit_iff_dom_eq_univ.not.mp α.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma coe_equivNotIsUnit (α : SingularSymmetricInverse n) :
    (equivNotIsUnit n α).1 = α.val := rfl

/-- The range of any element of `SingularSymmetricInverse n` is a proper subset of `Fin n`. -/
theorem ran_val_ne_univ (α : SingularSymmetricInverse n) :
    α.val.ran ≠ Set.univ := fun hran ↦ by
  obtain ⟨u, hu⟩ :=
    SymmetricInverseMonoid.isUnit_iff_dom_eq_univ.mpr (α.val.dom_star.trans hran)
  refine α.not_isUnit_val
    ⟨⟨α.val, star (u⁻¹ : (SymmetricInverseMonoid n)ˣ), ?_, ?_⟩, rfl⟩
  · simpa only [star_mul, star_star, star_one] using congrArg star
      (show (u⁻¹ : (SymmetricInverseMonoid n)ˣ) * star α.val = 1 by rw [← hu, Units.inv_mul])
  · simpa only [star_mul, star_star, star_one] using congrArg star
      (show star α.val * (u⁻¹ : (SymmetricInverseMonoid n)ˣ) = 1 by rw [← hu, Units.mul_inv])

/-- At $n = 0$, `SingularSymmetricInverse 0` is empty. -/
instance instIsEmptyZero : IsEmpty (SingularSymmetricInverse 0) :=
  ⟨fun α ↦ α.dom_val_ne_univ (Set.eq_univ_of_forall fun x ↦ x.elim0)⟩

/-- At $n = 1$, `SingularSymmetricInverse 1` has a unique element (the empty partial bijection). -/
instance instUniqueOne : Unique (SingularSymmetricInverse 1) where
  default := ⟨SymmetricInverseMonoid.eGen 0, fun h ↦ by
    rw [SymmetricInverseMonoid.dom_eGen] at h
    exact (h ▸ Set.mem_univ (0 : Fin 1) : (0 : Fin 1) ∈ ({(0 : Fin 1)}ᶜ : Set (Fin 1))) rfl⟩
  uniq α := ext <| SymmetricInverseMonoid.ext_mem_iff fun x y ↦ by
    fin_cases x; fin_cases y
    change _ ↔ 0 ∈ (SymmetricInverseMonoid.eGen (0 : Fin 1)).toPEquiv 0
    rw [SymmetricInverseMonoid.mem_toPEquiv_eGen_iff]
    exact ⟨fun h0 ↦ absurd (Set.eq_univ_of_forall fun z ↦ by
      fin_cases z; exact SymmetricInverseMonoid.mem_dom_iff.mpr ⟨0, h0⟩) α.dom_val_ne_univ,
      fun ⟨hne, _⟩ ↦ absurd rfl hne⟩

/-- East's generator $f_{i,j} \in \mathrm{Sing}(\mathcal{I}_n)$ ($i \ne j$), sending $j \mapsto i$,
undefined at $i$, and fixing all $k \notin \{i, j\}$. -/
@[expose] def fGen (i j : Fin n) (hij : i ≠ j) : SingularSymmetricInverse n :=
  let p : Fin n ≃. Fin n :=
    ⟨fun k ↦ if k = i then none else if k = j then some i else some k,
      fun k ↦ if k = j then none else if k = i then some j else some k,
      fun _ _ ↦ by split_ifs <;> grind⟩
  ⟨⟨p⟩, fun h ↦ by
    rcases SymmetricInverseMonoid.mem_dom_iff.mp
      (h ▸ Set.mem_univ i : i ∈ (⟨p⟩ : SymmetricInverseMonoid n).dom) with ⟨y, hy⟩
    change y ∈ p i at hy; simp [p] at hy⟩

lemma toPEquiv_fGen_apply (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    (fGen i j hij).val.toPEquiv k = if k = i then none else if k = j then some i else some k := rfl

theorem val_fGen (i j : Fin n) (hij : i ≠ j) :
    (fGen i j hij).val =
      SymmetricInverseMonoid.eGen i * SymmetricInverseMonoid.ofPerm (Equiv.swap i j) :=
  SymmetricInverseMonoid.ext_mem_iff fun x y ↦ by
    simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
      SymmetricInverseMonoid.mem_toPEquiv_eGen_iff, SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff]
    change y ∈ (if x = i then none else if x = j then some i else some x) ↔ _
    rcases eq_or_ne x i with rfl | hxi; · simp
    rcases eq_or_ne x j with rfl | hxj; · simp [hxi, Option.mem_def, eq_comm]
    simp [hxi, hxj, Equiv.swap_apply_of_ne_of_ne hxi hxj, Option.mem_def, eq_comm]

@[grind =] theorem mem_toPEquiv_fGen_iff {i j : Fin n} (hij : i ≠ j) {x y : Fin n} :
    y ∈ (fGen i j hij).val.toPEquiv x ↔ x ≠ i ∧ y = Equiv.swap i j x := by
  rw [val_fGen]; simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
    SymmetricInverseMonoid.mem_toPEquiv_eGen_iff, SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff]
  exact ⟨fun ⟨_, ⟨h1, rfl⟩, hy⟩ ↦ ⟨h1, hy⟩,
    fun ⟨h1, hy⟩ ↦ ⟨x, ⟨h1, rfl⟩, hy⟩⟩

@[simp, grind =] theorem dom_fGen (i j : Fin n) (hij : i ≠ j) :
    (fGen i j hij).val.dom = {i}ᶜ := Set.ext fun x ↦ by
  simp only [SymmetricInverseMonoid.mem_dom_iff, mem_toPEquiv_fGen_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hxi, _⟩ ↦ hxi, fun hxi ↦ ⟨Equiv.swap i j x, hxi, rfl⟩⟩

@[simp, grind =] theorem ran_fGen (i j : Fin n) (hij : i ≠ j) :
    (fGen i j hij).val.ran = {j}ᶜ := Set.ext fun y ↦ by
  simp only [SymmetricInverseMonoid.mem_ran_iff, mem_toPEquiv_fGen_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hxi, hy⟩ hyj ↦ hxi ?_, fun hyj ↦ ⟨Equiv.swap i j y, ?_, by simp⟩⟩
  · have h1 := congrArg (Equiv.swap i j) (hy.symm.trans hyj)
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
  · intro h; have h1 := congrArg (Equiv.swap i j) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1; exact hyj h1

/-- For $n \ge 2$, `SingularSymmetricInverse n` is nontrivial ($f_{0,1} \ne f_{1,0}$). -/
theorem nontrivial_of_two_le (hn : 2 ≤ n) : Nontrivial (SingularSymmetricInverse n) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  refine ⟨⟨fGen i₀ i₁ h01, fGen i₁ i₀ h01.symm, fun h ↦ ?_⟩⟩
  have hd := congrArg (fun α : SingularSymmetricInverse n ↦ α.val.dom) h
  rw [dom_fGen, dom_fGen] at hd; exact h01 (Set.singleton_injective (compl_injective hd))

end Basic
end SingularSymmetricInverse


/-! ### 2. East's Semigroup Presentation of $\mathrm{Sing}(\mathcal{I}_n)$ ($n \ge 2$) -/

/-- Generating alphabet $X_S = \{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid i \ne j\}$
for East's semigroup presentation of $\mathrm{Sing}(\mathcal{I}_n)$. -/
@[ext] structure SingSymmInvGen (n : ℕ) : Type where
  /-- First index of the generator pair. -/
  fst : Fin n
  /-- Second index of the generator pair. -/
  snd : Fin n
  /-- Distinctness condition on the generator pair. -/
  ne : fst ≠ snd
  deriving DecidableEq

/-- Evaluation of generators `SingSymmInvGen n` in `SingularSymmetricInverse n`. -/
@[expose] def singSymmInvEval (n : ℕ) (g : SingSymmInvGen n) : SingularSymmetricInverse n :=
  SingularSymmetricInverse.fGen g.fst g.snd g.ne

lemma singSymmInvEval_def (n : ℕ) (g : SingSymmInvGen n) :
    singSymmInvEval n g = SingularSymmetricInverse.fGen g.fst g.snd g.ne := rfl

@[simp, grind =] lemma singSymmInvEval_mk (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    singSymmInvEval n ⟨i, j, hij⟩ = SingularSymmetricInverse.fGen i j hij := rfl

/-- Defining relation predicate `(SI1)`–`(SI6)` and `(SI7)` on `FreeSemigroup (SingSymmInvGen n)`
for East's presentation of $\mathrm{Sing}(\mathcal{I}_n)$. -/
inductive SingSymmInvRel (n : ℕ) :
    FreeSemigroup (SingSymmInvGen n) → FreeSemigroup (SingSymmInvGen n) → Prop
  | si1 {i j : Fin n} (hij : i ≠ j) :
      SingSymmInvRel n (.of ⟨i, j, hij⟩ * .of ⟨j, i, hij.symm⟩ * .of ⟨i, j, hij⟩)
        (.of ⟨i, j, hij⟩)
  | si2a {i j : Fin n} (hij : i ≠ j) :
      SingSymmInvRel n (.of ⟨i, j, hij⟩ * .of ⟨i, j, hij⟩ * .of ⟨i, j, hij⟩)
        (.of ⟨i, j, hij⟩ * .of ⟨i, j, hij⟩)
  | si2b {i j : Fin n} (hij : i ≠ j) :
      SingSymmInvRel n (.of ⟨i, j, hij⟩ * .of ⟨i, j, hij⟩)
        (.of ⟨j, i, hij.symm⟩ * .of ⟨j, i, hij.symm⟩)
  | si3 {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      SingSymmInvRel n (.of ⟨i, j, hij⟩ * .of ⟨k, l, hkl⟩)
        (.of ⟨k, l, hkl⟩ * .of ⟨i, j, hij⟩)
  | si4 {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      SingSymmInvRel n (.of ⟨i, j, hij⟩ * .of ⟨j, i, hij.symm⟩)
        (.of ⟨i, k, hik⟩ * .of ⟨k, i, hik.symm⟩)
  | si7a {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      SingSymmInvRel n (.of ⟨i, j, hij⟩ * .of ⟨i, k, hik⟩)
        (.of ⟨j, k, hjk⟩ * .of ⟨i, j, hij⟩)
  | si7b {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      SingSymmInvRel n (.of ⟨j, k, hjk⟩ * .of ⟨i, j, hij⟩)
        (.of ⟨i, k, hik⟩ * .of ⟨j, k, hjk⟩)
  | si5 {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      SingSymmInvRel n (.of ⟨k, i, hik.symm⟩ * .of ⟨i, j, hij⟩ * .of ⟨j, k, hjk⟩)
        (.of ⟨k, j, hjk.symm⟩ * .of ⟨j, i, hij.symm⟩ * .of ⟨i, k, hik⟩)
  | si6 {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      SingSymmInvRel n
        (.of ⟨k, i, hik.symm⟩ * .of ⟨i, j, hij⟩ *
          .of ⟨j, k, hjk⟩ * .of ⟨k, l, hkl⟩)
        (.of ⟨k, l, hkl⟩ * .of ⟨l, i, hil.symm⟩ *
          .of ⟨i, j, hij⟩ * .of ⟨j, l, hjl⟩)

/-- Defining relation set $R_S \subseteq X_S^+ \times X_S^+$ for East's presentation of
$\mathrm{Sing}(\mathcal{I}_n)$. -/
@[expose] def singSymmInvRels (n : ℕ) :
    Set (FreeSemigroup (SingSymmInvGen n) × FreeSemigroup (SingSymmInvGen n)) :=
  {p | SingSymmInvRel n p.1 p.2}

lemma singSymmInvRels_def (n : ℕ) :
    singSymmInvRels n = {p | SingSymmInvRel n p.1 p.2} := rfl

@[simp, grind =] theorem mem_singSymmInvRels_iff {n : ℕ}
    {u v : FreeSemigroup (SingSymmInvGen n)} :
    (u, v) ∈ singSymmInvRels n ↔ SingSymmInvRel n u v := Iff.rfl

namespace SingularSymmetricInverse
section EastPresentation

private lemma singSymmInvRels_sound (n : ℕ) (u v : FreeSemigroup (SingSymmInvGen n))
    (h : (u, v) ∈ singSymmInvRels n) :
    FreeSemigroup.lift (singSymmInvEval n) u = FreeSemigroup.lift (singSymmInvEval n) v := by
  have hext {a b : SingularSymmetricInverse n}
      (h : ∀ x : Fin n, a.val.toPEquiv x = b.val.toPEquiv x) : a = b :=
    ext (SymmetricInverseMonoid.ext (PEquiv.ext h))
  have hm (a b : SingularSymmetricInverse n) (x : Fin n) :
      (a * b).val.toPEquiv x = (a.val.toPEquiv x).bind b.val.toPEquiv := rfl
  have hf (i j : Fin n) (hij : i ≠ j) :
      ⇑(fGen i j hij).val.toPEquiv =
        fun k ↦ if k = i then none else if k = j then some i else some k := rfl
  rcases mem_singSymmInvRels_iff.mp h with
    @⟨i, j, hij⟩ | @⟨i, j, hij⟩ | @⟨i, j, hij⟩ |
    @⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ | @⟨i, j, k, hij, hik, hjk⟩ |
    @⟨i, j, k, hij, hik, hjk⟩ | @⟨i, j, k, hij, hik, hjk⟩ | @⟨i, j, k, hij, hik, hjk⟩ |
    @⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ <;>
    simp only [map_mul, FreeSemigroup.lift_of, singSymmInvEval_mk] <;>
    refine hext fun x ↦ ?_ <;>
    simp only [hm, hf] <;>
    (iterate 4 (try (split_ifs <;> simp only [Option.bind_none, Option.bind_some]))) <;>
    grind

private def evalHom (n : ℕ) :
    PresentedSemigroup (singSymmInvRels n) →ₙ* SingularSymmetricInverse n :=
  PresentedSemigroup.lift (singSymmInvEval n) (singSymmInvRels_sound n)

private def fBar {n : ℕ} (i j : Fin n) (hij : i ≠ j) : PresentedSemigroup (singSymmInvRels n) :=
  PresentedSemigroup.of (singSymmInvRels n) ⟨i, j, hij⟩
private lemma evalHom_fBar {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    evalHom n (fBar i j hij) = fGen i j hij := by simp [evalHom, fBar]
private lemma rel_si1 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    fBar i j hij * fBar j i hij.symm * fBar i j hij = fBar i j hij :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si1 hij)
private lemma rel_si2a {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    fBar i j hij * fBar i j hij * fBar i j hij = fBar i j hij * fBar i j hij :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si2a hij)
private lemma rel_si2b {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    fBar i j hij * fBar i j hij = fBar j i hij.symm * fBar j i hij.symm :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si2b hij)
private lemma rel_si4 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    fBar i j hij * fBar j i hij.symm = fBar i k hik * fBar k i hik.symm :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si4 hij hik hjk)
private lemma rel_si7a {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    fBar i j hij * fBar i k hik = fBar j k hjk * fBar i j hij :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si7a hij hik hjk)
private lemma rel_si5 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    fBar k i hik.symm * fBar i j hij * fBar j k hjk =
      fBar k j hjk.symm * fBar j i hij.symm * fBar i k hik :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si5 hij hik hjk)
private lemma rel_si6 {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    fBar k i hik.symm * fBar i j hij * fBar j k hjk * fBar k l hkl =
      fBar k l hkl * fBar l i hil.symm * fBar i j hij * fBar j l hjl :=
  PresentedSemigroup.mk_eq_mk_of_mem (.si6 hij hik hil hjk hjl hkl)

private def z0 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
private def z1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩
private lemma z0_ne_z1 {n : ℕ} (hn : 2 ≤ n) : z0 hn ≠ z1 hn := fun h ↦ by
  have := congrArg Fin.val h; simp [z0, z1] at this
private def partner {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i = z0 hn then z1 hn else z0 hn
private lemma ne_partner {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : i ≠ partner hn i := by
  unfold partner; split_ifs with h; exacts [h ▸ z0_ne_z1 hn, h]
private def idempE {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    PresentedSemigroup (singSymmInvRels n) :=
  fBar i (partner hn i) (ne_partner hn i) * fBar (partner hn i) i (ne_partner hn i).symm
private lemma fBar_mul_symm_eq_idempE {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    fBar i j hij * fBar j i hij.symm = idempE hn i := by
  by_cases hjp : j = partner hn i; · subst hjp; rfl
  · exact rel_si4 hij (ne_partner hn i) hjp
private lemma idempE_mul_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    idempE hn i * idempE hn i = idempE hn i := by
  dsimp only [idempE]
  rw [← mul_assoc, mul_assoc (fBar i _ _) (fBar _ i _) (fBar i _ _), ← mul_assoc (fBar i _ _),
    rel_si1]
private lemma idempE_mul_fBar_left {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    idempE hn i * fBar i j hij = fBar i j hij := by
  rw [← fBar_mul_symm_eq_idempE hn hij, rel_si1]
private lemma fBar_mul_idempE_right {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    fBar i j hij * idempE hn j = fBar i j hij := by
  rw [← fBar_mul_symm_eq_idempE hn hij.symm, ← mul_assoc, rel_si1]
private lemma idempE_mul_idempE_eq_sq {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    idempE hn i * idempE hn j = fBar i j hij * fBar i j hij := by
  rw [← fBar_mul_symm_eq_idempE hn hij, ← fBar_mul_symm_eq_idempE hn hij.symm]
  calc (fBar i j hij * fBar j i hij.symm) * (fBar j i hij.symm * fBar i j hij)
      = fBar i j hij * (fBar j i hij.symm * fBar j i hij.symm) * fBar i j hij := by
        simp only [mul_assoc]
    _ = (fBar i j hij * fBar i j hij * fBar i j hij) * fBar i j hij := by
        rw [← rel_si2b hij]; simp only [mul_assoc]
    _ = fBar i j hij * fBar i j hij := by rw [rel_si2a hij, rel_si2a hij]
private lemma idempE_comm {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    idempE hn i * idempE hn j = idempE hn j * idempE hn i := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  rw [idempE_mul_idempE_eq_sq hn hij, idempE_mul_idempE_eq_sq hn hij.symm, rel_si2b hij]
private lemma idempE_mul_fBar_target {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    idempE hn j * fBar i j hij = fBar i j hij * fBar i j hij := by
  rw [← fBar_mul_symm_eq_idempE hn hij.symm, mul_assoc, rel_si2b hij, ← mul_assoc,
    rel_si2a hij.symm, rel_si2b hij.symm]
private lemma fBar_mul_idempE_source {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    fBar i j hij * idempE hn i = fBar i j hij * fBar i j hij := by
  rw [← fBar_mul_symm_eq_idempE hn hij, ← mul_assoc, rel_si2b hij, rel_si2a hij.symm,
    rel_si2b hij.symm]
private lemma idempE_comm_fBar {n : ℕ} (hn : 2 ≤ n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    idempE hn k * fBar i j hij = fBar i j hij * idempE hn k := by
  rw [← fBar_mul_symm_eq_idempE hn hik.symm, mul_assoc, rel_si7a hik hij hjk.symm, ← mul_assoc,
    rel_si7a hik.symm hjk.symm hij, mul_assoc, fBar_mul_symm_eq_idempE hn]
private lemma evalHom_idempE {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (evalHom n (idempE hn i)).val = SymmetricInverseMonoid.eGen i := by
  rw [idempE, map_mul, val_mul, evalHom_fBar, evalHom_fBar]
  refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
  simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff, mem_toPEquiv_fGen_iff,
    SymmetricInverseMonoid.mem_toPEquiv_eGen_iff]
  refine ⟨by rintro ⟨_, ⟨hxi, rfl⟩, _, rfl⟩; refine ⟨hxi, ?_⟩
             rw [Equiv.swap_comm (partner hn i) i, Equiv.swap_apply_self],
    fun ⟨hxi, hxy⟩ ↦ ⟨Equiv.swap i (partner hn i) x, ⟨hxi, rfl⟩, fun h ↦
      hxi (by simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using
        congrArg (Equiv.swap i (partner hn i)) h),
      by rw [← hxy, Equiv.swap_comm (partner hn i) i, Equiv.swap_apply_self]⟩⟩

private def liftIdx {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1)) : Fin n := ⟨(a : ℕ) + 1, by omega⟩
private lemma z0_ne_liftIdx {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1)) : z0 hn ≠ liftIdx hn a :=
  fun h ↦ by have := congrArg Fin.val h; simp [z0, liftIdx] at this
private lemma liftIdx_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (liftIdx hn) :=
  fun a b h ↦ Fin.ext (by
    have hv : (liftIdx hn a : ℕ) = liftIdx hn b := congrArg Fin.val h
    dsimp [liftIdx] at hv; omega)
private def trans0 {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j)
    (hij : i ≠ j) : PresentedSemigroup (singSymmInvRels n) :=
  fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm
private lemma idempE_z0_mul_trans0 {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (hij : i ≠ j) :
    idempE hn (z0 hn) * trans0 hn h0i h0j hij = trans0 hn h0i h0j hij := by
  dsimp only [trans0]; rw [← mul_assoc, ← mul_assoc, idempE_mul_fBar_left]
private lemma trans0_mul_idempE_z0 {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (hij : i ≠ j) :
    trans0 hn h0i h0j hij * idempE hn (z0 hn) = trans0 hn h0i h0j hij := by
  dsimp only [trans0]; rw [mul_assoc, fBar_mul_idempE_right]
private lemma trans0_symm {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (hij : i ≠ j) :
    trans0 hn h0i h0j hij = trans0 hn h0j h0i hij.symm := rel_si5 hij h0i.symm h0j.symm
private lemma trans0_mul_self {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (hij : i ≠ j) :
    trans0 hn h0i h0j hij * trans0 hn h0i h0j hij = idempE hn (z0 hn) := by
  dsimp only [trans0]
  calc (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm) *
          (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm)
      = fBar (z0 hn) i h0i * fBar i j hij * (fBar j (z0 hn) h0j.symm * fBar (z0 hn) i h0i *
          fBar i j hij) * fBar j (z0 hn) h0j.symm := by simp only [mul_assoc]
    _ = (fBar (z0 hn) i h0i * (fBar i j hij * fBar j i hij.symm)) * fBar i (z0 hn) h0i.symm *
          (fBar (z0 hn) j h0j * fBar j (z0 hn) h0j.symm) := by
        rw [rel_si5 h0i h0j hij]; simp only [mul_assoc]
    _ = idempE hn (z0 hn) := by
        rw [fBar_mul_symm_eq_idempE hn hij, fBar_mul_symm_eq_idempE hn h0j, fBar_mul_idempE_right,
          fBar_mul_symm_eq_idempE hn h0i, idempE_mul_self]
private lemma trans0_comm {n : ℕ} (hn : 2 ≤ n) {i j k l : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (h0k : z0 hn ≠ k) (h0l : z0 hn ≠ l) (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    trans0 hn h0i h0j hij * trans0 hn h0k h0l hkl =
      trans0 hn h0k h0l hkl * trans0 hn h0i h0j hij := by
  dsimp only [trans0]
  calc (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm) *
          (fBar (z0 hn) k h0k * fBar k l hkl * fBar l (z0 hn) h0l.symm)
      = (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm * fBar (z0 hn) k h0k) *
          fBar k l hkl * fBar l (z0 hn) h0l.symm := by simp only [mul_assoc]
    _ = fBar (z0 hn) k h0k * (fBar k i hik.symm * fBar i j hij * fBar j k hjk * fBar k l hkl) *
          fBar l (z0 hn) h0l.symm := by
        rw [rel_si6 hij h0i.symm hik h0j.symm hjk h0k]; simp only [mul_assoc]
    _ = fBar (z0 hn) k h0k * fBar k l hkl * (fBar l i hil.symm * fBar i j hij * fBar j l hjl *
          fBar l (z0 hn) h0l.symm) := by
        rw [rel_si6 hij hik hil hjk hjl hkl]; simp only [mul_assoc]
    _ = (fBar (z0 hn) k h0k * fBar k l hkl * fBar l (z0 hn) h0l.symm) *
          (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm) := by
        rw [rel_si6 hij hil h0i.symm hjl h0j.symm h0l.symm]; simp only [mul_assoc]
private lemma trans0_mul_trans0_mul_trans0 {n : ℕ} (hn : 2 ≤ n) {i j k : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (h0k : z0 hn ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    trans0 hn h0i h0j hij * trans0 hn h0j h0k hjk * trans0 hn h0i h0j hij =
      trans0 hn h0i h0k hik := by
  dsimp only [trans0]
  calc (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm) *
          (fBar (z0 hn) j h0j * fBar j k hjk * fBar k (z0 hn) h0k.symm) *
          (fBar (z0 hn) i h0i * fBar i j hij * fBar j (z0 hn) h0j.symm)
      = fBar (z0 hn) i h0i * fBar i j hij * ((fBar j (z0 hn) h0j.symm * fBar (z0 hn) j h0j) *
          fBar j k hjk) * (fBar k (z0 hn) h0k.symm * fBar (z0 hn) i h0i * fBar i j hij *
          fBar j (z0 hn) h0j.symm) := by simp only [mul_assoc]
    _ = fBar (z0 hn) i h0i * fBar i j hij * fBar j k hjk * (fBar k i hik.symm * fBar i j hij *
          fBar j k hjk * fBar k (z0 hn) h0k.symm) := by
        rw [fBar_mul_symm_eq_idempE hn h0j.symm, idempE_mul_fBar_left,
          ← rel_si6 hij hik h0i.symm hjk h0j.symm h0k.symm]
    _ = fBar (z0 hn) i h0i * (fBar i j hij * (fBar j k hjk * fBar k j hjk.symm) *
          fBar j i hij.symm) * fBar i k hik * fBar k (z0 hn) h0k.symm := by
        rw [rel_si5 hij hik hjk]; simp only [mul_assoc]
    _ = fBar (z0 hn) i h0i * fBar i k hik * fBar k (z0 hn) h0k.symm := by
        rw [fBar_mul_symm_eq_idempE hn hjk, fBar_mul_idempE_right, fBar_mul_symm_eq_idempE hn hij,
          fBar_mul_idempE_right]
private lemma trans0_braid_adj {n : ℕ} (hn : 2 ≤ n) {i j k : Fin n}
    (h0i : z0 hn ≠ i) (h0j : z0 hn ≠ j) (h0k : z0 hn ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    trans0 hn h0i h0j hij * trans0 hn h0j h0k hjk * trans0 hn h0i h0j hij =
      trans0 hn h0j h0k hjk * trans0 hn h0i h0j hij * trans0 hn h0j h0k hjk := by
  rw [trans0_mul_trans0_mul_trans0 hn h0i h0j h0k hij hik hjk, trans0_symm hn h0j h0k hjk,
    trans0_symm hn h0i h0j hij, trans0_symm hn h0i h0k hik]
  exact (trans0_mul_trans0_mul_trans0 hn h0k h0j h0i hjk.symm hik.symm hij.symm).symm

section CoxeterReduction
open TauCeti TauCeti.BraidGroup

private def Z0Sub (n : ℕ) (hn : 2 ≤ n) : Type :=
  {q : PresentedSemigroup (singSymmInvRels n) //
    idempE hn (z0 hn) * q = q ∧ q * idempE hn (z0 hn) = q}
private instance instMonoidZ0Sub {n : ℕ} (hn : 2 ≤ n) : Monoid (Z0Sub n hn) where
  one := ⟨idempE hn (z0 hn), idempE_mul_self hn (z0 hn), idempE_mul_self hn (z0 hn)⟩
  mul a b := ⟨a.1 * b.1, by rw [← mul_assoc, a.2.1], by rw [mul_assoc, b.2.2]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul a := Subtype.ext a.2.1
  mul_one a := Subtype.ext a.2.2
private lemma coxeterLiftable' {m : ℕ} {M : Type*} [Monoid M] (f : Fin (m - 1) → M)
    (h1 : ∀ i, f i * f i = 1) (h2 : ∀ {i j : Fin (m - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (h3 : ∀ {i j : Fin (m - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → f i * f j * f i = f j * f i * f j) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (m - 1)) (fun i ↦ MulOpposite.op (f i)) :=
  fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rw [CoxeterMatrix.diagonal, pow_one, ← MulOpposite.op_mul, h1, MulOpposite.op_one]
    have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [coxeterMatrixA_eq_three hadj, ← MulOpposite.op_mul, ← MulOpposite.op_pow]
      exact congrArg MulOpposite.op (by
        calc (f j * f i) ^ 3 = (f j * f i * f j) * (f i * f j * f i) := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = 1 := by rw [h3 hadj]; simp only [mul_assoc, ← mul_assoc (f j) (f j), h1, one_mul,
              ← mul_assoc (f i) (f i)])
    have hfar : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [coxeterMatrixA_eq_two hfar, ← MulOpposite.op_mul, ← MulOpposite.op_pow, pow_two]
    exact congrArg MulOpposite.op (by
      rw [mul_assoc (f j) (f i), ← mul_assoc (f i) (f j), h2 hfar]
      simp only [← mul_assoc, h1, one_mul])
private def t0 {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1 - 1)) : Z0Sub n hn :=
  ⟨trans0 hn (z0_ne_liftIdx hn (strand k)) (z0_ne_liftIdx hn (strandSucc k))
      (fun h ↦ strand_ne_strandSucc k (liftIdx_injective hn h)),
    idempE_z0_mul_trans0 hn _ _ _, trans0_mul_idempE_z0 hn _ _ _⟩
private lemma t0_mul_t0 {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1 - 1)) : t0 hn k * t0 hn k = 1 :=
  Subtype.ext (trans0_mul_self hn (z0_ne_liftIdx hn _) (z0_ne_liftIdx hn _) _)
private lemma t0_comm {n : ℕ} (hn : 2 ≤ n) {k l : Fin (n - 1 - 1)}
    (h : (k : ℕ) + 2 ≤ l ∨ (l : ℕ) + 2 ≤ k) : t0 hn k * t0 hn l = t0 hn l * t0 hn k := by
  have hne {a b : Fin (n - 1)} (hab : (a : ℕ) ≠ (b : ℕ)) : liftIdx hn a ≠ liftIdx hn b :=
    fun h' ↦ hab (congrArg Fin.val (liftIdx_injective hn h'))
  exact Subtype.ext (trans0_comm hn (z0_ne_liftIdx hn _) (z0_ne_liftIdx hn _)
    (z0_ne_liftIdx hn _) (z0_ne_liftIdx hn _) _ (hne (by simp; omega)) (hne (by simp; omega))
    (hne (by simp; omega)) (hne (by simp; omega)) _)
private lemma t0_braid {n : ℕ} (hn : 2 ≤ n) {k l : Fin (n - 1 - 1)}
    (h : (k : ℕ) + 1 = l ∨ (l : ℕ) + 1 = k) :
    t0 hn k * t0 hn l * t0 hn k = t0 hn l * t0 hn k * t0 hn l := Subtype.ext <| by
  have hadj (a b : Fin (n - 1 - 1)) (hab : (a : ℕ) + 1 = b) :
      (t0 hn a).1 * (t0 hn b).1 * (t0 hn a).1 = (t0 hn b).1 * (t0 hn a).1 * (t0 hn b).1 := by
    have hs : strandSucc a = strand b := Fin.ext (by simp [hab])
    have h13 : liftIdx hn (strand a) ≠ liftIdx hn (strandSucc b) := fun h' ↦ by
      have := congrArg Fin.val (liftIdx_injective hn h'); simp at this; omega
    rw [show (t0 hn a).1 = trans0 hn (z0_ne_liftIdx hn (strand a)) (z0_ne_liftIdx hn (strand b))
        (fun h' ↦ strand_ne_strandSucc a (liftIdx_injective hn (hs ▸ h'))) by
      dsimp only [t0]; congr 1; exact congrArg (liftIdx hn) hs]
    exact trans0_braid_adj hn (z0_ne_liftIdx hn (strand a))
      (z0_ne_liftIdx hn (strand b)) (z0_ne_liftIdx hn (strandSucc b)) _ h13 _
  rcases h with hkl | hlk <;> [exact hadj k l hkl; exact (hadj l k hlk).symm]
private noncomputable def perm0Sub {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    Z0Sub n hn :=
  MulOpposite.unop ((permCoxeterSystem (n - 1)).lift ⟨fun k ↦ MulOpposite.op (t0 hn k),
    coxeterLiftable' (t0 hn) (t0_mul_t0 hn) (t0_comm hn) (t0_braid hn)⟩ σ)
private noncomputable def perm0 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    PresentedSemigroup (singSymmInvRels n) := (perm0Sub hn σ).1
private lemma idempE_z0_mul_perm0 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    idempE hn (z0 hn) * perm0 hn σ = perm0 hn σ := (perm0Sub hn σ).2.1
private lemma perm0_mul_idempE_z0 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    perm0 hn σ * idempE hn (z0 hn) = perm0 hn σ := (perm0Sub hn σ).2.2
private lemma perm0_one {n : ℕ} (hn : 2 ≤ n) : perm0 hn 1 = idempE hn (z0 hn) :=
  congrArg Subtype.val (by simp [perm0Sub] : perm0Sub hn 1 = 1)
private lemma perm0_mul {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin (n - 1))) :
    perm0 hn (σ * τ) = perm0 hn τ * perm0 hn σ := congrArg Subtype.val
  (by simp [perm0Sub] : perm0Sub hn (σ * τ) = perm0Sub hn τ * perm0Sub hn σ)
private lemma perm0_transposition {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1 - 1)) :
    perm0 hn (transposition k) = (t0 hn k).1 := by
  simp [perm0, perm0Sub, ← permCoxeterSystem_simple]
private lemma perm0_swap {n : ℕ} (hn : 2 ≤ n) {a b : Fin (n - 1)} (hab : a ≠ b) :
    perm0 hn (Equiv.swap a b) = trans0 hn (z0_ne_liftIdx hn a) (z0_ne_liftIdx hn b)
      (fun h ↦ hab (liftIdx_injective hn h)) := by
  have hlt : ∀ (d : ℕ) (a b : Fin (n - 1)), (a : ℕ) < (b : ℕ) →
      (b : ℕ) - (a : ℕ) = d + 1 → ∀ (hab : a ≠ b), perm0 hn (Equiv.swap a b) =
        trans0 hn (z0_ne_liftIdx hn a) (z0_ne_liftIdx hn b)
          (fun h ↦ hab (liftIdx_injective hn h)) := fun d ↦ by
    induction d with
    | zero =>
      intro a b hltab hd hab; let k : Fin (n - 1 - 1) := ⟨a, by omega⟩
      have ha : strand k = a := Fin.ext (by simp [k])
      have hb : strandSucc k = b := Fin.ext (by simp [k]; omega)
      rw [show Equiv.swap a b = transposition k by rw [transposition_eq_swap, ha, hb],
        perm0_transposition]; simp [t0, ha, hb]
    | succ d ih =>
      intro a b hltab hd hab; let k : Fin (n - 1 - 1) := ⟨a, by omega⟩
      let a' : Fin (n - 1) := strandSucc k; have ha : strand k = a := Fin.ext (by simp [k])
      have ha'b : (a' : ℕ) < (b : ℕ) := by simp [a', k]; omega
      have hne1 : a ≠ a' := ha ▸ strand_ne_strandSucc k
      have hne2 : a' ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
      have hs : Equiv.swap a b = transposition k * Equiv.swap a' b * transposition k := by
        rw [transposition_eq_swap, ha]; ext x
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> grind
      rw [hs, perm0_mul, perm0_mul, perm0_transposition]; simp only [t0, ha]
      rw [← mul_assoc, ih a' b ha'b (by simp [a', k]; omega) hne2]
      exact trans0_mul_trans0_mul_trans0 hn (z0_ne_liftIdx hn a) (z0_ne_liftIdx hn a')
        (z0_ne_liftIdx hn b) (fun h ↦ hne1 (liftIdx_injective hn h))
        (fun h ↦ hab (liftIdx_injective hn h)) (fun h ↦ hne2 (liftIdx_injective hn h))
  rcases hab.lt_or_gt with h | h
  · exact hlt ((b : ℕ) - (a : ℕ) - 1) a b h (by omega) hab
  · rw [Equiv.swap_comm, trans0_symm]
    exact hlt ((a : ℕ) - (b : ℕ) - 1) b a h (by omega) hab.symm

private def embedPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    Equiv.Perm (Fin n) where
  toFun x := if (x : ℕ) = 0 then x else liftIdx hn (σ ⟨(x : ℕ) - 1, by omega⟩)
  invFun x := if (x : ℕ) = 0 then x else liftIdx hn (σ⁻¹ ⟨(x : ℕ) - 1, by omega⟩)
  left_inv x := by
    by_cases hx : (x : ℕ) = 0; · simp [hx]
    have hi : σ⁻¹ (σ ⟨(x : ℕ) - 1, by omega⟩) = ⟨(x : ℕ) - 1, by omega⟩ := σ.left_inv _
    simp only [hx, ↓reduceIte, liftIdx, Nat.add_one_ne_zero, Nat.add_sub_cancel, Fin.eta, hi]
    exact Fin.ext (by dsimp; omega)
  right_inv x := by
    by_cases hx : (x : ℕ) = 0; · simp [hx]
    have hi : σ (σ⁻¹ ⟨(x : ℕ) - 1, by omega⟩) = ⟨(x : ℕ) - 1, by omega⟩ := σ.right_inv _
    simp only [hx, ↓reduceIte, liftIdx, Nat.add_one_ne_zero, Nat.add_sub_cancel, Fin.eta, hi]
    exact Fin.ext (by dsimp; omega)

private lemma embedPerm_z0 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    embedPerm hn σ (z0 hn) = z0 hn := by simp [embedPerm, z0]
private lemma embedPerm_liftIdx {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    (a : Fin (n - 1)) : embedPerm hn σ (liftIdx hn a) = liftIdx hn (σ a) := by
  simp [embedPerm, liftIdx]
private lemma embedPerm_one {n : ℕ} (hn : 2 ≤ n) : embedPerm hn 1 = 1 := Equiv.ext fun x ↦ by
  by_cases hx : (x : ℕ) = 0; · simp [embedPerm, hx]
  exact Fin.ext (by simp [embedPerm, liftIdx, hx]; omega)
private lemma embedPerm_mul {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin (n - 1))) :
    embedPerm hn (σ * τ) = embedPerm hn σ * embedPerm hn τ := Equiv.ext fun x ↦ by
  by_cases hx : (x : ℕ) = 0; · rw [show x = z0 hn from Fin.ext hx]; simp [embedPerm_z0]
  obtain ⟨a, rfl⟩ : ∃ a : Fin (n - 1), liftIdx hn a = x :=
    ⟨⟨(x : ℕ) - 1, by omega⟩, Fin.ext (by simp [liftIdx]; omega)⟩
  simp [embedPerm_liftIdx]
private lemma embedPerm_transposition {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1 - 1)) :
    embedPerm hn (transposition k) =
      Equiv.swap (liftIdx hn (strand k)) (liftIdx hn (strandSucc k)) := Equiv.ext fun x ↦ by
  by_cases hx : (x : ℕ) = 0
  · rw [show x = z0 hn from Fin.ext hx, embedPerm_z0,
      Equiv.swap_apply_of_ne_of_ne (z0_ne_liftIdx hn _) (z0_ne_liftIdx hn _)]
  obtain ⟨a, rfl⟩ : ∃ a : Fin (n - 1), liftIdx hn a = x :=
    ⟨⟨(x : ℕ) - 1, by omega⟩, Fin.ext (by simp [liftIdx]; omega)⟩
  rw [embedPerm_liftIdx, transposition_eq_swap]
  rcases eq_or_ne a (strand k) with rfl | h1; · simp
  rcases eq_or_ne a (strandSucc k) with rfl | h2; · simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ h1 (liftIdx_injective hn h)) (fun h ↦ h2 (liftIdx_injective hn h))]

private lemma evalHom_trans0 {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h0i : z0 hn ≠ i)
    (h0j : z0 hn ≠ j) (hij : i ≠ j) : (evalHom n (trans0 hn h0i h0j hij)).val =
      SymmetricInverseMonoid.eGen (z0 hn) * SymmetricInverseMonoid.ofPerm (Equiv.swap i j) := by
  have hb (a b : Fin n) (hab : a ≠ b) (o : Option (Fin n)) :
      o.bind (fGen a b hab).val.toPEquiv = Option.rec none
        (fun x ↦ if x = a then none else if x = b then some a else some x) o := by
    cases o <;> rfl
  refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
  have hlhs : (evalHom n (trans0 hn h0i h0j hij)).val.toPEquiv x =
      if x = z0 hn then none else some (Equiv.swap i j x) := by
    have hm (a b : SingularSymmetricInverse n) (z : Fin n) :
        (a * b).val.toPEquiv z = (a.val.toPEquiv z).bind b.val.toPEquiv := rfl
    rw [trans0, map_mul, map_mul, evalHom_fBar, evalHom_fBar, evalHom_fBar, hm, hm,
      toPEquiv_fGen_apply, hb, hb]
    rcases eq_or_ne x (z0 hn) with rfl | hx0; · simp
    rcases eq_or_ne x i with rfl | hxi; · simp [hx0, h0i, h0j]
    rcases eq_or_ne x j with rfl | hxj; · simp [hx0, hxi, hij, h0i.symm]
    simp [hx0, hxi, hxj, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rw [hlhs, SymmetricInverseMonoid.mem_toPEquiv_mul_iff]
  simp only [SymmetricInverseMonoid.mem_toPEquiv_eGen_iff,
    SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff]
  rcases eq_or_ne x (z0 hn) with rfl | hx0; · simp [Option.mem_def]
  simp only [hx0, ↓reduceIte, Option.mem_def, Option.some.injEq, ne_eq, not_false_eq_true,
    true_and]
  exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, fun ⟨z, hxz, hz⟩ ↦ (hxz ▸ hz).symm⟩

private lemma evalHom_perm0 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    (evalHom n (perm0 hn σ)).val =
      SymmetricInverseMonoid.eGen (z0 hn) * SymmetricInverseMonoid.ofPerm (embedPerm hn σ) := by
  have hecomm (τ : Equiv.Perm (Fin (n - 1))) :
      SymmetricInverseMonoid.ofPerm (embedPerm hn τ) * SymmetricInverseMonoid.eGen (z0 hn) =
        SymmetricInverseMonoid.eGen (z0 hn) * SymmetricInverseMonoid.ofPerm (embedPerm hn τ) := by
    refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
    simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
      SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff,
      SymmetricInverseMonoid.mem_toPEquiv_eGen_iff]
    exact ⟨fun ⟨_, hz, hz0, hy⟩ ↦
        ⟨x, ⟨fun hx0 ↦ hz0 (hz ▸ hx0 ▸ embedPerm_z0 hn τ), rfl⟩, hy ▸ hz⟩,
      fun ⟨z, ⟨hx0, hxz⟩, hy⟩ ↦ ⟨y, hxz ▸ hy, fun hy0 ↦ hx0 ((embedPerm hn τ).injective
        ((hxz ▸ hy).symm.trans (hy0.trans (embedPerm_z0 hn τ).symm))), rfl⟩⟩
  obtain ⟨ω, rfl⟩ := (permCoxeterSystem (n - 1)).wordProd_surjective σ
  rw [permCoxeterSystem_wordProd]; induction ω with
  | nil => simp [perm0_one, embedPerm_one, evalHom_idempE]
  | cons k ω ih =>
    rw [List.map_cons, List.prod_cons, perm0_mul, map_mul, val_mul, perm0_transposition, ih,
      embedPerm_mul, SymmetricInverseMonoid.ofPerm_mul,
      show (evalHom n (t0 hn k).1).val = SymmetricInverseMonoid.eGen (z0 hn) *
        SymmetricInverseMonoid.ofPerm (embedPerm hn (transposition k)) by
        rw [embedPerm_transposition]
        exact evalHom_trans0 hn (z0_ne_liftIdx hn _) (z0_ne_liftIdx hn _) _,
      mul_assoc (SymmetricInverseMonoid.eGen (z0 hn)),
      ← mul_assoc (SymmetricInverseMonoid.ofPerm (embedPerm hn _)), hecomm,
      ← mul_assoc (SymmetricInverseMonoid.eGen (z0 hn)),
      ← mul_assoc (SymmetricInverseMonoid.eGen (z0 hn)),
      SymmetricInverseMonoid.eGen_mul_eGen, mul_assoc]

private def e0Gen {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1)) : Z0Sub n hn :=
  ⟨idempE hn (z0 hn) * idempE hn (liftIdx hn a), by rw [← mul_assoc, idempE_mul_self],
    by rw [mul_assoc, idempE_comm hn (liftIdx hn a), ← mul_assoc, idempE_mul_self]⟩
private lemma e0Gen_mul_self {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1)) :
    e0Gen hn a * e0Gen hn a = e0Gen hn a := Subtype.ext <| by
  change (idempE hn (z0 hn) * idempE hn (liftIdx hn a)) *
      (idempE hn (z0 hn) * idempE hn (liftIdx hn a)) = _
  rw [← mul_assoc (idempE hn (z0 hn) * _), mul_assoc (idempE hn (z0 hn)),
    idempE_comm hn (liftIdx hn a), ← mul_assoc (idempE hn (z0 hn)), idempE_mul_self, mul_assoc,
    idempE_mul_self]; rfl
private lemma e0Gen_comm {n : ℕ} (hn : 2 ≤ n) (a b : Fin (n - 1)) :
    e0Gen hn a * e0Gen hn b = e0Gen hn b * e0Gen hn a := Subtype.ext <| by
  have h1 (x y : Fin (n - 1)) : (e0Gen hn x * e0Gen hn y).1 =
      idempE hn (z0 hn) * idempE hn (liftIdx hn x) * idempE hn (liftIdx hn y) := by
    change (idempE hn (z0 hn) * idempE hn (liftIdx hn x)) *
      (idempE hn (z0 hn) * idempE hn (liftIdx hn y)) = _
    rw [← mul_assoc (idempE hn (z0 hn) * _), mul_assoc (idempE hn (z0 hn)),
      idempE_comm hn (liftIdx hn x), ← mul_assoc (idempE hn (z0 hn)), idempE_mul_self]
  rw [h1 a b, h1 b a, mul_assoc, idempE_comm hn (liftIdx hn a), ← mul_assoc]
private lemma listE0Gen_comm {n : ℕ} (hn : 2 ≤ n) (l : List (Fin (n - 1))) (a : Fin (n - 1)) :
    (l.map (e0Gen hn)).prod * e0Gen hn a = e0Gen hn a * (l.map (e0Gen hn)).prod := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.prod_cons, mul_assoc, ih,
      ← mul_assoc (e0Gen hn b), e0Gen_comm hn b a]
private lemma listE0Gen_perm {n : ℕ} (hn : 2 ≤ n) {l₁ l₂ : List (Fin (n - 1))}
    (hp : l₁.Perm l₂) : (l₁.map (e0Gen hn)).prod = (l₂.map (e0Gen hn)).prod := by
  induction hp with
  | nil => rfl | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.map_cons, List.prod_cons, ← mul_assoc, e0Gen_comm hn]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private noncomputable def e0ProdSub {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1))) :
    Z0Sub n hn := (S.toList.map (e0Gen hn)).prod
private noncomputable def e0Prod {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1))) :
    PresentedSemigroup (singSymmInvRels n) := (e0ProdSub hn S).1
private lemma e0Prod_empty {n : ℕ} (hn : 2 ≤ n) : e0Prod hn ∅ = idempE hn (z0 hn) := by
  simp [e0Prod, e0ProdSub]; rfl
private lemma idempE_z0_mul_e0Prod {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1))) :
    idempE hn (z0 hn) * e0Prod hn S = e0Prod hn S := (e0ProdSub hn S).2.1
private lemma e0Prod_mul_idempE_z0 {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1))) :
    e0Prod hn S * idempE hn (z0 hn) = e0Prod hn S := (e0ProdSub hn S).2.2
private lemma e0ProdSub_mul_e0Gen {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1)))
    (a : Fin (n - 1)) : e0ProdSub hn S * e0Gen hn a = e0ProdSub hn (insert a S) := by
  by_cases ha : a ∈ S
  · rw [Finset.insert_eq_of_mem ha]
    have hl : ∀ l : List (Fin (n - 1)), a ∈ l →
        (l.map (e0Gen hn)).prod * e0Gen hn a = (l.map (e0Gen hn)).prod := fun l hal ↦ by
      induction l with
      | nil => cases hal
      | cons b l ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc]
        rcases List.mem_cons.mp hal with rfl | hmem
        · rw [listE0Gen_comm, ← mul_assoc, e0Gen_mul_self]
        · rw [ih hmem]
    exact hl S.toList (Finset.mem_toList.mpr ha)
  · dsimp only [e0ProdSub]
    rw [listE0Gen_perm hn (Finset.toList_insert ha), List.map_cons, List.prod_cons, listE0Gen_comm]
private lemma e0Prod_mul_idempE {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1)))
    (a : Fin (n - 1)) : e0Prod hn S * idempE hn (liftIdx hn a) = e0Prod hn (insert a S) := by
  rw [show e0Prod hn S * idempE hn (liftIdx hn a) = (e0ProdSub hn S * e0Gen hn a).1 by
    change _ = e0Prod hn S * (idempE hn (z0 hn) * idempE hn (liftIdx hn a))
    rw [← mul_assoc, e0Prod_mul_idempE_z0], e0ProdSub_mul_e0Gen]; rfl
private lemma idempE_mul_e0Prod {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1))
    (S : Finset (Fin (n - 1))) :
    idempE hn (liftIdx hn a) * e0Prod hn S = e0Prod hn (insert a S) :=
  (show idempE hn (liftIdx hn a) * e0Prod hn S = (e0Gen hn a * e0ProdSub hn S).1 by
    change _ = (idempE hn (z0 hn) * idempE hn (liftIdx hn a)) * e0Prod hn S
    rw [idempE_comm hn (z0 hn), mul_assoc, idempE_z0_mul_e0Prod]).trans (congrArg Subtype.val
      ((listE0Gen_comm hn S.toList a).symm.trans (e0ProdSub_mul_e0Gen hn S a)))
private lemma e0Prod_singleton {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1)) :
    e0Prod hn {a} = idempE hn (z0 hn) * idempE hn (liftIdx hn a) := by
  rw [show ({a} : Finset _) = insert a ∅ from rfl, ← e0Prod_mul_idempE, e0Prod_empty]
private lemma e0Prod_mul_e0Prod {n : ℕ} (hn : 2 ≤ n) (S₁ S₂ : Finset (Fin (n - 1))) :
    e0Prod hn S₁ * e0Prod hn S₂ = e0Prod hn (S₁ ∪ S₂) := by
  classical
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty => rw [e0Prod_empty, e0Prod_mul_idempE_z0, Finset.union_empty]
  | @insert a S₂ _ ih =>
    rw [← e0Prod_mul_idempE hn S₂ a, ← mul_assoc, ih S₁, e0Prod_mul_idempE, Finset.union_insert]
private lemma trans0_mul_idempE {n : ℕ} (hn : 2 ≤ n) {i j m : Fin n} (h0i : z0 hn ≠ i)
    (h0j : z0 hn ≠ j) (hij : i ≠ j) (h0m : z0 hn ≠ m) : trans0 hn h0i h0j hij * idempE hn m =
      idempE hn (Equiv.swap i j m) * trans0 hn h0i h0j hij := by
  have hbase {a b : Fin n} (h0a : z0 hn ≠ a) (h0b : z0 hn ≠ b) (hab : a ≠ b) :
      trans0 hn h0a h0b hab * idempE hn a = idempE hn b * trans0 hn h0a h0b hab := by
    dsimp only [trans0]
    rw [mul_assoc, mul_assoc, ← idempE_comm_fBar hn h0b.symm hab.symm h0a,
      ← mul_assoc (fBar a b hab), fBar_mul_idempE_source hn hab, ← idempE_mul_fBar_target hn hab,
      mul_assoc (idempE hn b), ← mul_assoc (fBar (z0 hn) a h0a),
      ← idempE_comm_fBar hn h0a h0b hab]; simp only [mul_assoc]
  by_cases hmi : m = i; · subst hmi; simpa using hbase h0i h0j hij
  by_cases hmj : m = j
  · subst hmj; rw [trans0_symm, Equiv.swap_apply_right]; exact hbase h0j h0i hij.symm
  rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]; dsimp only [trans0]
  rw [mul_assoc, ← idempE_comm_fBar hn h0j.symm (Ne.symm hmj) h0m, ← mul_assoc,
    mul_assoc (fBar (z0 hn) i h0i), ← idempE_comm_fBar hn hij (Ne.symm hmi) (Ne.symm hmj),
    ← mul_assoc, ← idempE_comm_fBar hn h0i h0m (Ne.symm hmi)]; simp only [mul_assoc]
private lemma perm0_mul_idempE {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    (a : Fin (n - 1)) :
    perm0 hn σ * idempE hn (liftIdx hn a) = idempE hn (liftIdx hn (σ⁻¹ a)) * perm0 hn σ := by
  obtain ⟨ω, rfl⟩ := (permCoxeterSystem (n - 1)).wordProd_surjective σ
  rw [permCoxeterSystem_wordProd]; induction ω generalizing a with
  | nil => simp [perm0_one, idempE_comm]
  | cons k ω ih =>
    rw [List.map_cons, List.prod_cons, perm0_mul, perm0_transposition, mul_assoc,
      show (t0 hn k).1 * idempE hn (liftIdx hn a) =
        idempE hn (liftIdx hn (transposition k a)) * (t0 hn k).1 by
        dsimp only [t0]
        rw [trans0_mul_idempE hn _ _ _ (z0_ne_liftIdx hn a), transposition_eq_swap]; congr 2
        rcases eq_or_ne a (strand k) with rfl | h1; · simp
        rcases eq_or_ne a (strandSucc k) with rfl | h2; · simp
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ h1 (liftIdx_injective hn h)) (fun h ↦ h2 (liftIdx_injective hn h))],
      ← mul_assoc, ih, mul_inv_rev, Equiv.Perm.mul_apply,
      show (transposition k)⁻¹ = transposition k from
        inv_eq_of_mul_eq_one_right (transposition_mul_self k), mul_assoc]
private lemma evalHom_e0Prod {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (n - 1))) :
    (evalHom n (e0Prod hn S)).val = SymmetricInverseMonoid.eGen (z0 hn) *
      SymmetricInverseMonoid.partialId ((liftIdx hn '' (S : Set (Fin (n - 1))))ᶜ) := by
  have hl : ∀ l : List (Fin (n - 1)), (evalHom n (l.map (e0Gen hn)).prod.1).val =
      SymmetricInverseMonoid.eGen (z0 hn) * SymmetricInverseMonoid.partialId
        {x : Fin n | ∀ a ∈ l, liftIdx hn a ≠ x} := fun l ↦ by
    induction l with
    | nil =>
      change (evalHom n (idempE hn (z0 hn))).val = _
      rw [evalHom_idempE, show {x : Fin n | ∀ a ∈ ([] : List (Fin (n - 1))),
        liftIdx hn a ≠ x} = Set.univ from Set.ext fun _ ↦ by simp,
        SymmetricInverseMonoid.partialId_univ, mul_one]
    | cons a l ih =>
      have hmul : (evalHom n ((e0Gen hn a * (l.map (e0Gen hn)).prod).1)).val =
          (evalHom n (idempE hn (z0 hn) * idempE hn (liftIdx hn a))).val *
            (evalHom n (l.map (e0Gen hn)).prod.1).val := by
        change (evalHom n ((e0Gen hn a).1 * _)).val = _; rw [map_mul, val_mul]; rfl
      rw [List.map_cons, List.prod_cons, hmul, map_mul, val_mul, evalHom_idempE, evalHom_idempE,
        ih, SymmetricInverseMonoid.eGen_eq_partialId (liftIdx hn a),
        SymmetricInverseMonoid.eGen_eq_partialId (z0 hn)]
      simp only [SymmetricInverseMonoid.partialId_mul_partialId]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hx0, hxa⟩, _, hl⟩ ↦ ⟨hx0, fun b hb ↦
          (List.mem_cons.mp hb).elim (fun h ↦ h ▸ Ne.symm hxa) (hl b)⟩,
        fun ⟨hx0, hl⟩ ↦ ⟨⟨hx0, (hl a (List.mem_cons_self ..)).symm⟩, hx0,
          fun b hb ↦ hl b (List.mem_cons_of_mem a hb)⟩⟩
  rw [e0Prod, e0ProdSub, hl]; congr 2; ext x; simp [Set.mem_image, eq_comm]
private def idxOf {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : x ≠ z0 hn) : Fin (n - 1) :=
  ⟨(x : ℕ) - 1, by have : (x : ℕ) ≠ 0 := fun h ↦ hx (Fin.ext h); omega⟩
private lemma liftIdx_idxOf {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : x ≠ z0 hn) :
    liftIdx hn (idxOf hn hx) = x :=
  Fin.ext (by have : (x : ℕ) ≠ 0 := fun h ↦ hx (Fin.ext h); simp [liftIdx, idxOf]; omega)
private def leftFactor {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    PresentedSemigroup (singSymmInvRels n) :=
  if h : a = z0 hn then idempE hn (z0 hn) else fBar a (z0 hn) h
private def rightFactor {n : ℕ} (hn : 2 ≤ n) (b : Fin n) :
    PresentedSemigroup (singSymmInvRels n) :=
  if h : b = z0 hn then idempE hn (z0 hn) else fBar (z0 hn) b (Ne.symm h)
private lemma leftFactor_z0 {n : ℕ} (hn : 2 ≤ n) :
    leftFactor hn (z0 hn) = idempE hn (z0 hn) := by simp [leftFactor]
private lemma leftFactor_ne {n : ℕ} (hn : 2 ≤ n) {a : Fin n} (ha : a ≠ z0 hn) :
    leftFactor hn a = fBar a (z0 hn) ha := by simp [leftFactor, ha]
private lemma rightFactor_z0 {n : ℕ} (hn : 2 ≤ n) :
    rightFactor hn (z0 hn) = idempE hn (z0 hn) := by simp [rightFactor]
private lemma rightFactor_ne {n : ℕ} (hn : 2 ≤ n) {b : Fin n} (hb : b ≠ z0 hn) :
    rightFactor hn b = fBar (z0 hn) b (Ne.symm hb) := by simp [rightFactor, hb]

private lemma rightFactor_mul_leftFactor {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    rightFactor hn a * leftFactor hn a = idempE hn (z0 hn) := by
  by_cases h : a = z0 hn
  · subst h; rw [rightFactor_z0, leftFactor_z0, idempE_mul_self]
  · rw [rightFactor_ne hn h, leftFactor_ne hn h, fBar_mul_symm_eq_idempE hn]

private lemma evalHom_leftFactor {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    (evalHom n (leftFactor hn a)).val = SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) a) *
      SymmetricInverseMonoid.eGen (z0 hn) := by
  by_cases h : a = z0 hn
  · subst h; rw [leftFactor_z0, evalHom_idempE, Equiv.swap_self,
      show Equiv.refl (Fin n) = 1 from rfl, SymmetricInverseMonoid.ofPerm_one, one_mul]
  simp only [leftFactor_ne hn h, evalHom_fBar]
  refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
  simp only [mem_toPEquiv_fGen_iff, SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
    SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff, SymmetricInverseMonoid.mem_toPEquiv_eGen_iff]
  constructor
  · rintro ⟨hxa, rfl⟩
    refine ⟨Equiv.swap (z0 hn) a x, rfl, fun hsw ↦ hxa ?_, by rw [Equiv.swap_comm]⟩
    have h1 := congrArg (Equiv.swap (z0 hn) a) hsw
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1; exact h1
  · rintro ⟨_, rfl, hz0, rfl⟩
    exact ⟨fun hxa ↦ hz0 (by subst hxa; simp), by rw [Equiv.swap_comm]⟩

private lemma evalHom_rightFactor {n : ℕ} (hn : 2 ≤ n) (b : Fin n) :
    (evalHom n (rightFactor hn b)).val = SymmetricInverseMonoid.eGen (z0 hn) *
      SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) b) := by
  by_cases h : b = z0 hn
  · subst h; rw [rightFactor_z0, evalHom_idempE, Equiv.swap_self,
      show Equiv.refl (Fin n) = 1 from rfl, SymmetricInverseMonoid.ofPerm_one, mul_one]
  simp only [rightFactor_ne hn h, evalHom_fBar]
  refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
  simp only [mem_toPEquiv_fGen_iff, SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
    SymmetricInverseMonoid.mem_toPEquiv_eGen_iff, SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff]
  exact ⟨fun ⟨hx0, hy⟩ ↦ ⟨x, ⟨hx0, rfl⟩, hy⟩, fun ⟨_, ⟨hx0, hzx⟩, hy⟩ ↦ ⟨hx0, hzx ▸ hy⟩⟩

private lemma fBar_eq_normal {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n - 1)),
      fBar i j hij = leftFactor hn i * perm0 hn σ * rightFactor hn j := by
  by_cases hi : i = z0 hn
  · subst hi; exact ⟨1, by rw [perm0_one, leftFactor_z0, rightFactor_ne hn hij.symm,
      idempE_mul_self, idempE_mul_fBar_left]⟩
  by_cases hj : j = z0 hn
  · subst hj; exact ⟨1, by rw [perm0_one, leftFactor_ne hn hi, rightFactor_z0, mul_assoc,
      idempE_mul_self, fBar_mul_idempE_right]⟩
  let a := idxOf hn hi; let b := idxOf hn hj
  have hab : a ≠ b := fun h ↦ hij ((liftIdx_idxOf hn hi).symm.trans
    (congrArg (liftIdx hn) h |>.trans (liftIdx_idxOf hn hj)))
  refine ⟨Equiv.swap a b, ?_⟩
  rw [perm0_swap hn hab, leftFactor_ne hn hi, rightFactor_ne hn hj,
    show trans0 hn (z0_ne_liftIdx hn a) (z0_ne_liftIdx hn b)
      (fun h ↦ hab (liftIdx_injective hn h)) = trans0 hn (Ne.symm hi) (Ne.symm hj) hij by
      congr 1 <;> exact liftIdx_idxOf hn _]
  dsimp only [trans0]
  calc fBar i j hij = idempE hn i * fBar i j hij * idempE hn j := by
        rw [idempE_mul_fBar_left, fBar_mul_idempE_right]
    _ = _ := by
        rw [← fBar_mul_symm_eq_idempE hn hi, ← fBar_mul_symm_eq_idempE hn hj]
        simp only [mul_assoc]

private lemma rightFactor_mul_leftFactor_normal {n : ℕ} (hn : 2 ≤ n) (b i : Fin n) :
    ∃ (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))),
      rightFactor hn b * leftFactor hn i = e0Prod hn S * perm0 hn σ := by
  by_cases hbi : b = i
  · subst hbi; exact ⟨∅, 1, by rw [rightFactor_mul_leftFactor, e0Prod_empty, perm0_one,
      idempE_mul_self]⟩
  by_cases hb : b = z0 hn
  · subst hb; have hi : i ≠ z0 hn := Ne.symm hbi; refine ⟨{idxOf hn hi}, 1, ?_⟩
    rw [rightFactor_z0, leftFactor_ne hn hi, idempE_mul_fBar_target,
      ← idempE_mul_idempE_eq_sq hn hi, perm0_one, e0Prod_singleton, liftIdx_idxOf,
      mul_assoc, idempE_comm hn i (z0 hn), ← mul_assoc, idempE_mul_self, idempE_comm]
  by_cases hi : i = z0 hn
  · subst hi; refine ⟨{idxOf hn hb}, 1, ?_⟩
    rw [rightFactor_ne hn hb, leftFactor_z0, fBar_mul_idempE_source,
      ← idempE_mul_idempE_eq_sq hn (Ne.symm hb), perm0_one, e0Prod_singleton, liftIdx_idxOf,
      mul_assoc, idempE_comm hn b (z0 hn), ← mul_assoc, idempE_mul_self, idempE_comm]
  let a := idxOf hn hb; let c := idxOf hn hi
  have hac : a ≠ c := fun h ↦ hbi ((liftIdx_idxOf hn hb).symm.trans
    (congrArg (liftIdx hn) h |>.trans (liftIdx_idxOf hn hi)))
  refine ⟨{c}, Equiv.swap a c, ?_⟩
  rw [rightFactor_ne hn hb, leftFactor_ne hn hi, perm0_swap hn hac,
    show trans0 hn (z0_ne_liftIdx hn a) (z0_ne_liftIdx hn c)
      (fun h ↦ hac (liftIdx_injective hn h)) = trans0 hn (Ne.symm hb) (Ne.symm hi) hbi by
      congr 1 <;> exact liftIdx_idxOf hn _, e0Prod_singleton, liftIdx_idxOf]
  calc fBar (z0 hn) b (Ne.symm hb) * fBar i (z0 hn) hi =
        fBar (z0 hn) b (Ne.symm hb) * (idempE hn b * idempE hn i) * fBar i (z0 hn) hi := by
        rw [← mul_assoc, fBar_mul_idempE_right, mul_assoc, idempE_mul_fBar_left]
    _ = (fBar (z0 hn) b (Ne.symm hb) * idempE hn i) * fBar b i hbi * fBar i (z0 hn) hi := by
        rw [idempE_mul_idempE_eq_sq hn hbi, ← idempE_mul_fBar_target hn hbi]; simp only [mul_assoc]
    _ = (idempE hn (z0 hn) * idempE hn i) * trans0 hn (Ne.symm hb) (Ne.symm hi) hbi := by
        conv_rhs => rw [idempE_comm hn (z0 hn) i, mul_assoc (idempE hn i), idempE_z0_mul_trans0]
        rw [← idempE_comm_fBar hn (Ne.symm hb) (Ne.symm hi) hbi]
        dsimp only [trans0]; simp only [mul_assoc]

private lemma perm0_mul_e0Prod {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    (S : Finset (Fin (n - 1))) :
    ∃ S' : Finset (Fin (n - 1)), perm0 hn σ * e0Prod hn S = e0Prod hn S' * perm0 hn σ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by rw [e0Prod_empty, perm0_mul_idempE_z0, idempE_z0_mul_perm0]⟩
  | @insert a S _ ih =>
    obtain ⟨S', hS'⟩ := ih; refine ⟨insert (σ⁻¹ a) S', ?_⟩
    rw [← e0Prod_mul_idempE hn S a, ← mul_assoc, hS', mul_assoc, perm0_mul_idempE,
      ← mul_assoc, e0Prod_mul_idempE]

private lemma exists_normal_form {n : ℕ} (hn : 2 ≤ n)
    (q : PresentedSemigroup (singSymmInvRels n)) :
    ∃ (a b : Fin n) (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))),
      q = leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b := by
  induction q using PresentedSemigroup.inductionOn with | h w =>
  induction w using FreeSemigroup.recOnMul with
  | ih1 g =>
    obtain ⟨i, j, hij⟩ := g; obtain ⟨σ, hσ⟩ := fBar_eq_normal hn hij; refine ⟨i, j, ∅, σ, ?_⟩
    change fBar i j hij = _
    rw [hσ, e0Prod_empty, mul_assoc (leftFactor hn i) (idempE hn (z0 hn)), idempE_z0_mul_perm0]
  | ih2 g w _ ih =>
    obtain ⟨a, b, S, σ, hq⟩ := ih; obtain ⟨i, j, hij⟩ := g
    obtain ⟨τ, hτ⟩ := fBar_eq_normal hn hij
    obtain ⟨S₁, ρ, hr⟩ := rightFactor_mul_leftFactor_normal hn j a
    obtain ⟨S₂, hS₂⟩ := perm0_mul_e0Prod hn τ S₁
    obtain ⟨S₃, hS₃⟩ := perm0_mul_e0Prod hn (ρ * τ) S
    refine ⟨i, b, S₂ ∪ S₃, σ * (ρ * τ), ?_⟩
    rw [map_mul, PresentedSemigroup.mk_of]
    change fBar i j hij * PresentedSemigroup.mk (singSymmInvRels n) w = _
    rw [hτ, hq]
    calc (leftFactor hn i * perm0 hn τ * rightFactor hn j) *
            (leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b)
        = leftFactor hn i * (perm0 hn τ * (rightFactor hn j * leftFactor hn a)) *
            e0Prod hn S * perm0 hn σ * rightFactor hn b := by simp only [mul_assoc]
      _ = leftFactor hn i * e0Prod hn S₂ * (perm0 hn (ρ * τ) * e0Prod hn S) *
            perm0 hn σ * rightFactor hn b := by
          rw [hr, ← mul_assoc (perm0 hn τ), hS₂, mul_assoc (e0Prod hn S₂), ← perm0_mul]
          simp only [mul_assoc]
      _ = leftFactor hn i * e0Prod hn (S₂ ∪ S₃) * perm0 hn (σ * (ρ * τ)) * rightFactor hn b := by
          rw [hS₃]; simp only [mul_assoc]
          rw [← mul_assoc (e0Prod hn S₂), e0Prod_mul_e0Prod,
            ← mul_assoc (perm0 hn (ρ * τ)), ← perm0_mul]

private lemma leftFactor_mul_idempE_shift {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : Fin n}
    (hne : a₁ ≠ a₂) :
    ∃ (S' : Finset (Fin (n - 1))) (σ' : Equiv.Perm (Fin (n - 1))),
      leftFactor hn a₁ * idempE hn (Equiv.swap (z0 hn) a₁ a₂) =
        leftFactor hn a₂ * e0Prod hn S' * perm0 hn σ' := by
  by_cases ha1 : a₁ = z0 hn
  · subst ha1; have ha2 : a₂ ≠ z0 hn := hne.symm; refine ⟨{idxOf hn ha2}, 1, ?_⟩
    rw [Equiv.swap_self, Equiv.refl_apply, leftFactor_z0, leftFactor_ne hn ha2, perm0_one,
      e0Prod_singleton, liftIdx_idxOf]
    have h0a : (idempE hn (z0 hn) * idempE hn a₂) * idempE hn (z0 hn) =
        idempE hn (z0 hn) * idempE hn a₂ := by
      rw [mul_assoc, idempE_comm hn a₂ (z0 hn), ← mul_assoc, idempE_mul_self]
    calc idempE hn (z0 hn) * idempE hn a₂ = fBar a₂ (z0 hn) ha2 * idempE hn a₂ := by
          rw [idempE_comm, idempE_mul_idempE_eq_sq hn ha2, ← fBar_mul_idempE_source hn ha2]
      _ = fBar a₂ (z0 hn) ha2 * (idempE hn (z0 hn) * idempE hn a₂) := by
          conv_lhs => rw [← fBar_mul_idempE_right hn ha2, mul_assoc]
      _ = fBar a₂ (z0 hn) ha2 * (idempE hn (z0 hn) * idempE hn a₂) * idempE hn (z0 hn) := by
          rw [mul_assoc (fBar a₂ (z0 hn) ha2), h0a]
  by_cases ha2 : a₂ = z0 hn
  · subst ha2; refine ⟨{idxOf hn ha1}, 1, ?_⟩
    rw [Equiv.swap_apply_left, leftFactor_ne hn ha1, leftFactor_z0, perm0_one,
      e0Prod_singleton, liftIdx_idxOf]
    calc fBar a₁ (z0 hn) ha1 * idempE hn a₁ = idempE hn (z0 hn) * idempE hn a₁ := by
          rw [fBar_mul_idempE_source hn ha1, ← idempE_mul_idempE_eq_sq hn ha1, idempE_comm]
      _ = idempE hn (z0 hn) * (idempE hn (z0 hn) * idempE hn a₁) * idempE hn (z0 hn) := by
          rw [← mul_assoc (idempE hn (z0 hn)), idempE_mul_self, mul_assoc,
            idempE_comm hn a₁ (z0 hn), ← mul_assoc, idempE_mul_self, idempE_comm]
  have hsw : Equiv.swap (z0 hn) a₁ a₂ = a₂ := Equiv.swap_apply_of_ne_of_ne ha2 hne.symm
  let c₁ := idxOf hn ha1; let c₂ := idxOf hn ha2
  have hc : c₂ ≠ c₁ := fun h ↦ hne ((liftIdx_idxOf hn ha2).symm.trans
    (congrArg (liftIdx hn) h |>.trans (liftIdx_idxOf hn ha1))).symm
  refine ⟨{c₁}, Equiv.swap c₂ c₁, ?_⟩
  rw [hsw, leftFactor_ne hn ha1, leftFactor_ne hn ha2, perm0_swap hn hc,
    show trans0 hn (z0_ne_liftIdx hn c₂) (z0_ne_liftIdx hn c₁)
      (fun h ↦ hc (liftIdx_injective hn h)) = trans0 hn (Ne.symm ha2) (Ne.symm ha1) hne.symm
      by congr 1 <;> exact liftIdx_idxOf hn _, e0Prod_singleton, liftIdx_idxOf]
  calc fBar a₁ (z0 hn) ha1 * idempE hn a₂ = idempE hn a₂ * fBar a₁ (z0 hn) ha1 :=
        (idempE_comm_fBar hn ha1 hne (Ne.symm ha2)).symm
    _ = (idempE hn a₂ * idempE hn a₂) * (idempE hn a₁ * fBar a₁ (z0 hn) ha1) := by
        rw [idempE_mul_self, idempE_mul_fBar_left]
    _ = fBar a₂ (z0 hn) ha2 * fBar (z0 hn) a₂ (Ne.symm ha2) *
          (idempE hn a₁ * fBar a₂ a₁ hne.symm) * fBar a₁ (z0 hn) ha1 := by
        rw [mul_assoc (idempE hn a₂) (idempE hn a₂), ← mul_assoc (idempE hn a₂) (idempE hn a₁),
          idempE_mul_idempE_eq_sq hn hne.symm, ← idempE_mul_fBar_target hn hne.symm,
          ← fBar_mul_symm_eq_idempE hn ha2]; simp only [mul_assoc]
    _ = fBar a₂ (z0 hn) ha2 * (idempE hn (z0 hn) * idempE hn a₁) *
          trans0 hn (Ne.symm ha2) (Ne.symm ha1) hne.symm := by
        conv_rhs => rw [idempE_comm hn (z0 hn) a₁, ← mul_assoc (fBar a₂ (z0 hn) ha2),
          mul_assoc (fBar a₂ (z0 hn) ha2 * idempE hn a₁), idempE_z0_mul_trans0]
        dsimp only [trans0]; simp only [mul_assoc]
        rw [← mul_assoc (fBar (z0 hn) a₂ _),
          ← idempE_comm_fBar hn (Ne.symm ha2) (Ne.symm ha1) hne.symm, mul_assoc]

private lemma idempE_mul_rightFactor_shift {n : ℕ} (hn : 2 ≤ n) {b₁ b₂ : Fin n}
    (hne : b₁ ≠ b₂) :
    ∃ (S' : Finset (Fin (n - 1))) (σ' : Equiv.Perm (Fin (n - 1))),
      idempE hn (Equiv.swap (z0 hn) b₁ b₂) * rightFactor hn b₁ =
        e0Prod hn S' * perm0 hn σ' * rightFactor hn b₂ := by
  by_cases hb1 : b₁ = z0 hn
  · subst hb1; have hb2 : b₂ ≠ z0 hn := hne.symm; refine ⟨{idxOf hn hb2}, 1, ?_⟩
    rw [Equiv.swap_self, Equiv.refl_apply, rightFactor_z0, rightFactor_ne hn hb2, perm0_one,
      e0Prod_singleton, liftIdx_idxOf]
    calc idempE hn b₂ * idempE hn (z0 hn) = idempE hn b₂ * fBar (z0 hn) b₂ hb2.symm := by
          rw [idempE_comm, idempE_mul_idempE_eq_sq hn hb2.symm,
            ← idempE_mul_fBar_target hn hb2.symm]
      _ = (idempE hn (z0 hn) * idempE hn b₂) * idempE hn (z0 hn) *
            fBar (z0 hn) b₂ hb2.symm := by
          rw [mul_assoc _ (idempE hn (z0 hn)), idempE_mul_fBar_left,
            idempE_comm hn (z0 hn) b₂, mul_assoc, idempE_mul_fBar_left]
  by_cases hb2 : b₂ = z0 hn
  · subst hb2; refine ⟨{idxOf hn hb1}, 1, ?_⟩
    rw [Equiv.swap_apply_left, rightFactor_ne hn hb1, rightFactor_z0, perm0_one,
      e0Prod_singleton, liftIdx_idxOf, mul_assoc _ (idempE hn (z0 hn)), idempE_mul_self]
    calc idempE hn b₁ * fBar (z0 hn) b₁ (Ne.symm hb1) = idempE hn (z0 hn) * idempE hn b₁ := by
          rw [idempE_mul_fBar_target hn (Ne.symm hb1), ← idempE_mul_idempE_eq_sq hn (Ne.symm hb1)]
      _ = (idempE hn (z0 hn) * idempE hn b₁) * idempE hn (z0 hn) := by
          rw [mul_assoc, idempE_comm hn b₁ (z0 hn), ← mul_assoc, idempE_mul_self]
  have hsw : Equiv.swap (z0 hn) b₁ b₂ = b₂ := Equiv.swap_apply_of_ne_of_ne hb2 hne.symm
  let c₁ := idxOf hn hb1; let c₂ := idxOf hn hb2
  have hc : c₁ ≠ c₂ := fun h ↦ hne ((liftIdx_idxOf hn hb1).symm.trans
    (congrArg (liftIdx hn) h |>.trans (liftIdx_idxOf hn hb2)))
  refine ⟨{c₂}, Equiv.swap c₁ c₂, ?_⟩
  rw [hsw, rightFactor_ne hn hb1, rightFactor_ne hn hb2, perm0_swap hn hc,
    show trans0 hn (z0_ne_liftIdx hn c₁) (z0_ne_liftIdx hn c₂)
      (fun h ↦ hc (liftIdx_injective hn h)) = trans0 hn (Ne.symm hb1) (Ne.symm hb2) hne by
      congr 1 <;> exact liftIdx_idxOf hn _, e0Prod_singleton, liftIdx_idxOf]
  calc idempE hn b₂ * fBar (z0 hn) b₁ (Ne.symm hb1) =
        fBar (z0 hn) b₁ (Ne.symm hb1) * idempE hn b₂ :=
        idempE_comm_fBar hn (Ne.symm hb1) (Ne.symm hb2) hne
    _ = (fBar (z0 hn) b₁ (Ne.symm hb1) * idempE hn b₁) * (idempE hn b₂ * idempE hn b₂) := by
        rw [fBar_mul_idempE_right, idempE_mul_self]
    _ = (fBar (z0 hn) b₁ (Ne.symm hb1) * idempE hn b₂) * fBar b₁ b₂ hne *
          (fBar b₂ (z0 hn) hb2 * fBar (z0 hn) b₂ (Ne.symm hb2)) := by
        rw [mul_assoc (fBar (z0 hn) b₁ _), ← mul_assoc (idempE hn b₁) (idempE hn b₂),
          idempE_mul_idempE_eq_sq hn hne, ← idempE_mul_fBar_target hn hne,
          ← fBar_mul_symm_eq_idempE hn hb2]; simp only [mul_assoc]
    _ = idempE hn (z0 hn) * idempE hn b₂ *
          trans0 hn (Ne.symm hb1) (Ne.symm hb2) hne * fBar (z0 hn) b₂ (Ne.symm hb2) := by
        rw [idempE_comm hn (z0 hn) b₂, mul_assoc (idempE hn b₂), idempE_z0_mul_trans0,
          ← idempE_comm_fBar hn (Ne.symm hb1) (Ne.symm hb2) hne]
        dsimp only [trans0]; simp only [mul_assoc]

private lemma mem_toPEquiv_normal_iff {n : ℕ} (hn : 2 ≤ n) (a b : Fin n)
    (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))) (x y : Fin n) : y ∈ (evalHom n
      (leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b)).val.toPEquiv x ↔
      x ≠ a ∧ Equiv.swap (z0 hn) a x ∉ liftIdx hn '' (S : Set (Fin (n - 1))) ∧
        y = Equiv.swap (z0 hn) b (embedPerm hn σ (Equiv.swap (z0 hn) a x)) := by
  simp only [map_mul, val_mul, evalHom_leftFactor, evalHom_e0Prod, evalHom_perm0,
    evalHom_rightFactor, SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
    SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff, SymmetricInverseMonoid.mem_toPEquiv_eGen_iff,
    SymmetricInverseMonoid.mem_toPEquiv_partialId_iff]
  have hxa_iff : Equiv.swap (z0 hn) a x ≠ z0 hn ↔ x ≠ a :=
    (Equiv.swap (z0 hn) a).injective.ne_iff' (Equiv.swap_apply_right (z0 hn) a)
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, rfl⟩, hu, rfl⟩, _, ⟨_, rfl⟩, hxS, rfl⟩,
      _, ⟨_, rfl⟩, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
    exact ⟨hxa_iff.mp hu, hxS, rfl⟩
  · rintro ⟨hxa, hxS, rfl⟩
    let u := Equiv.swap (z0 hn) a x; have hu : u ≠ z0 hn := hxa_iff.mpr hxa
    have hv : embedPerm hn σ u ≠ z0 hn := fun h ↦
      hu ((embedPerm hn σ).injective (h.trans (embedPerm_z0 hn σ).symm))
    exact ⟨embedPerm hn σ u, ⟨u, ⟨u, ⟨u, rfl, hu, rfl⟩, u, ⟨hu, rfl⟩, hxS, rfl⟩,
      u, ⟨hu, rfl⟩, rfl⟩, embedPerm hn σ u, ⟨hv, rfl⟩, rfl⟩
private lemma not_mem_dom_normal {n : ℕ} (hn : 2 ≤ n) (a b : Fin n)
    (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))) :
    a ∉ (evalHom n (leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b)).val.dom := by
  rw [SymmetricInverseMonoid.mem_dom_iff]
  rintro ⟨y, hy⟩; exact ((mem_toPEquiv_normal_iff hn a b S σ a y).mp hy).1 rfl
private lemma mem_S_of_not_mem_dom_normal {n : ℕ} (hn : 2 ≤ n) {a b x : Fin n} (hxa : x ≠ a)
    (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))) (hx : x ∉
      (evalHom n (leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b)).val.dom) :
    ∃ h0 : Equiv.swap (z0 hn) a x ≠ z0 hn, idxOf hn h0 ∈ S := by
  have h0 : Equiv.swap (z0 hn) a x ≠ z0 hn :=
    (Equiv.swap (z0 hn) a).injective.ne_iff' (Equiv.swap_apply_right (z0 hn) a) |>.mpr hxa
  refine ⟨h0, by_contra fun hc ↦ hx (SymmetricInverseMonoid.mem_dom_iff.mpr
    ⟨Equiv.swap (z0 hn) b (embedPerm hn σ (Equiv.swap (z0 hn) a x)),
      (mem_toPEquiv_normal_iff ..).mpr ⟨hxa, fun ⟨c, hcS, hcu⟩ ↦
        hc (liftIdx_injective hn ((liftIdx_idxOf hn h0).trans hcu.symm) ▸ hcS), rfl⟩⟩)⟩
private lemma not_mem_ran_normal {n : ℕ} (hn : 2 ≤ n) (a b : Fin n)
    (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))) :
    b ∉ (evalHom n (leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b)).val.ran := by
  rw [SymmetricInverseMonoid.mem_ran_iff]; rintro ⟨x, hx⟩
  obtain ⟨hxa, _, hby⟩ := (mem_toPEquiv_normal_iff hn a b S σ x b).mp hx
  have h1 : embedPerm hn σ (Equiv.swap (z0 hn) a x) = z0 hn := by
    have h2 := congrArg (Equiv.swap (z0 hn) b) hby
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h2; exact h2.symm
  have h2 := (embedPerm hn σ).injective (h1.trans (embedPerm_z0 hn σ).symm)
  exact hxa ((Equiv.swap (z0 hn) a).injective (h2.trans (Equiv.swap_apply_right (z0 hn) a).symm))
private lemma mem_S_of_not_mem_ran_normal {n : ℕ} (hn : 2 ≤ n) {a b y : Fin n} (hyb : y ≠ b)
    (S : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin (n - 1))) (hy : y ∉
      (evalHom n (leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b)).val.ran) :
    ∃ h0 : Equiv.swap (z0 hn) b y ≠ z0 hn, σ⁻¹ (idxOf hn h0) ∈ S := by
  have h0 : Equiv.swap (z0 hn) b y ≠ z0 hn :=
    (Equiv.swap (z0 hn) b).injective.ne_iff' (Equiv.swap_apply_right (z0 hn) b) |>.mpr hyb
  refine ⟨h0, by_contra fun hc ↦ hy (SymmetricInverseMonoid.mem_ran_iff.mpr ?_)⟩
  let u := liftIdx hn (σ⁻¹ (idxOf hn h0))
  refine ⟨Equiv.swap (z0 hn) a u, (mem_toPEquiv_normal_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
  · exact (Equiv.swap (z0 hn) a).injective.ne_iff' (Equiv.swap_apply_left (z0 hn) a) |>.mpr
      (z0_ne_liftIdx hn _).symm
  · rintro ⟨c, hcS, hcu⟩; exact hc (liftIdx_injective hn (by simpa [u] using hcu) ▸ hcS)
  · rw [Equiv.swap_apply_self]; dsimp only [u]
    rw [embedPerm_liftIdx, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      liftIdx_idxOf, Equiv.swap_apply_self]
private lemma perm_induction_on_support' {m : ℕ} {P : Equiv.Perm (Fin m) → Prop} (h1 : P 1)
    (hstep : ∀ {a b : Fin m} {τ : Equiv.Perm (Fin m)}, a ≠ b →
      a ∈ (Equiv.swap a b * τ).support → b ∈ (Equiv.swap a b * τ).support →
      τ.support ⊆ (Equiv.swap a b * τ).support → P τ → P (Equiv.swap a b * τ))
    (σ : Equiv.Perm (Fin m)) : P σ := by
  suffices h : ∀ (k : ℕ) (σ : Equiv.Perm (Fin m)), σ.support.card = k → P σ from h _ σ rfl
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro σ hk; by_cases hs1 : σ = 1; · exact hs1 ▸ h1
  obtain ⟨a, ha⟩ :=
    Finset.nonempty_iff_ne_empty.mpr (Equiv.Perm.support_eq_empty_iff.not.mpr hs1)
  let b := σ a; have hab : a ≠ b := (Equiv.Perm.mem_support.mp ha).symm
  have hb : b ∈ σ.support := Equiv.Perm.mem_support.mpr fun hbb ↦ hab (σ.injective hbb).symm
  let τ := Equiv.swap a b * σ
  have hσ : σ = Equiv.swap a b * τ := by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsub : τ.support ⊆ σ.support.erase a := fun x hx ↦ by
    rw [Equiv.Perm.mem_support] at hx; rw [Finset.mem_erase, Equiv.Perm.mem_support]
    refine ⟨fun hxa ↦ hx (by simp [τ, hxa, b]), fun htx ↦ hx ?_⟩
    have hxa : x ≠ a := fun h ↦ (h ▸ Equiv.Perm.mem_support.mp ha) htx
    have hxb : x ≠ b := fun h ↦ hab ((σ.injective (htx.trans h)).symm.trans h)
    simp [τ, htx, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hlt := hk ▸ (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha)
  rw [hσ]; exact hstep hab (hσ ▸ ha) (hσ ▸ hb)
    (hσ ▸ hsub.trans (Finset.erase_subset a σ.support)) (ih _ hlt τ rfl)

private lemma e0Prod_mul_perm0_of_support_subset {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin (n - 1))} {τ : Equiv.Perm (Fin (n - 1))} (hτ : τ.support ⊆ S) :
    e0Prod hn S * perm0 hn τ = e0Prod hn S := by
  have hpair (a b : Fin (n - 1)) (hab : a ≠ b) : idempE hn (z0 hn) * idempE hn (liftIdx hn a) *
      idempE hn (liftIdx hn b) * perm0 hn (Equiv.swap a b) =
        idempE hn (z0 hn) * idempE hn (liftIdx hn a) * idempE hn (liftIdx hn b) := by
    let e0 := idempE hn (z0 hn); let ia := liftIdx hn a; let ib := liftIdx hn b
    let ea := idempE hn ia; let eb := idempE hn ib
    have h0a := z0_ne_liftIdx hn a; have h0b := z0_ne_liftIdx hn b
    have hiab : ia ≠ ib := fun h ↦ hab (liftIdx_injective hn h)
    rw [perm0_swap hn hab]; dsimp only [trans0]
    calc e0 * ea * eb * (fBar (z0 hn) ia h0a * fBar ia ib hiab * fBar ib (z0 hn) h0b.symm)
        = (e0 * (ea * fBar (z0 hn) ia h0a)) * (eb * fBar ia ib hiab) *
            fBar ib (z0 hn) h0b.symm := by
          simp only [mul_assoc]; rw [← mul_assoc eb (fBar (z0 hn) _ _),
            show eb * fBar (z0 hn) ia h0a = fBar (z0 hn) ia h0a * eb from
              idempE_comm_fBar hn h0a h0b hiab]; simp only [mul_assoc]
      _ = (e0 * ea) * (ea * eb) * fBar ib (z0 hn) h0b.symm := by
          rw [idempE_mul_fBar_target hn h0a, ← idempE_mul_idempE_eq_sq hn h0a,
            idempE_mul_fBar_target hn hiab, ← idempE_mul_idempE_eq_sq hn hiab,
            ← mul_assoc e0, idempE_mul_self]
      _ = ea * eb * (e0 * fBar ib (z0 hn) h0b.symm) := by
          simp only [mul_assoc]; rw [← mul_assoc ea ea, idempE_mul_self, ← mul_assoc e0 ea,
            idempE_comm hn (z0 hn) ia, mul_assoc ea, ← mul_assoc e0 eb,
            idempE_comm hn (z0 hn) ib, mul_assoc eb, ← mul_assoc ea]
      _ = e0 * ea * eb := by
          rw [idempE_mul_fBar_target hn h0b.symm, ← idempE_mul_idempE_eq_sq hn h0b.symm,
            ← mul_assoc, mul_assoc ea eb, idempE_mul_self, mul_assoc ea,
            idempE_comm hn ib, ← mul_assoc, idempE_comm hn ia]
  refine perm_induction_on_support'
    (P := fun σ ↦ σ.support ⊆ S → e0Prod hn S * perm0 hn σ = e0Prod hn S)
    (fun _ ↦ by rw [perm0_one, e0Prod_mul_idempE_z0])
    (fun {a b _} hab ha hb hsub' ih hsub ↦ ?_) τ hτ
  have ha' : e0Prod hn S * idempE hn (liftIdx hn a) = e0Prod hn S := by
    rw [e0Prod_mul_idempE, Finset.insert_eq_of_mem (hsub ha)]
  have hb' : e0Prod hn S * idempE hn (liftIdx hn b) = e0Prod hn S := by
    rw [e0Prod_mul_idempE, Finset.insert_eq_of_mem (hsub hb)]
  rw [perm0_mul, ← mul_assoc, ih (hsub'.trans hsub)]
  calc e0Prod hn S * perm0 hn (Equiv.swap a b)
      = e0Prod hn S * (idempE hn (z0 hn) * idempE hn (liftIdx hn a) * idempE hn (liftIdx hn b) *
          perm0 hn (Equiv.swap a b)) := by
        simp only [← mul_assoc (e0Prod hn S), e0Prod_mul_idempE_z0, ha', hb']
    _ = e0Prod hn S := by
        rw [hpair a b hab]; simp only [← mul_assoc (e0Prod hn S), e0Prod_mul_idempE_z0, ha', hb']

private lemma evalHom_injective (n : ℕ) (hn : 2 ≤ n) : Function.Injective (evalHom n) := by
  intro q₁ q₂ hq
  obtain ⟨a₁, b₁, S₁, σ₁, rfl⟩ := exists_normal_form hn q₁
  obtain ⟨a₂, b₂, S₂, σ₂, rfl⟩ := exists_normal_form hn q₂
  have ha : ∃ S₁' σ₁', leftFactor hn a₁ * e0Prod hn S₁ * perm0 hn σ₁ * rightFactor hn b₁ =
      leftFactor hn a₂ * e0Prod hn S₁' * perm0 hn σ₁' * rightFactor hn b₁ := by
    by_cases ha12 : a₁ = a₂; · subst ha12; exact ⟨S₁, σ₁, rfl⟩
    obtain ⟨h0, hcS⟩ := mem_S_of_not_mem_dom_normal hn (Ne.symm ha12) S₁ σ₁
      (hq ▸ not_mem_dom_normal hn a₂ b₂ S₂ σ₂)
    obtain ⟨Sa, σa, hsh⟩ := leftFactor_mul_idempE_shift hn ha12
    obtain ⟨Sb, hSb⟩ := perm0_mul_e0Prod hn σa S₁
    refine ⟨Sa ∪ Sb, σ₁ * σa, ?_⟩
    rw [← show idempE hn (Equiv.swap (z0 hn) a₁ a₂) * e0Prod hn S₁ = e0Prod hn S₁ by
      rw [← liftIdx_idxOf hn h0, idempE_mul_e0Prod, Finset.insert_eq_of_mem hcS]]
    simp only [← mul_assoc, hsh]
    rw [mul_assoc _ (perm0 hn σa), hSb, ← mul_assoc _ (e0Prod hn Sb),
      mul_assoc (leftFactor hn a₂), e0Prod_mul_e0Prod, mul_assoc _ (perm0 hn σa), ← perm0_mul]
  rcases ha with ⟨S₁, σ₁, hq1⟩; rw [hq1] at hq ⊢
  have hb : ∃ S₁' σ₁', leftFactor hn a₂ * e0Prod hn S₁ * perm0 hn σ₁ * rightFactor hn b₁ =
      leftFactor hn a₂ * e0Prod hn S₁' * perm0 hn σ₁' * rightFactor hn b₂ := by
    by_cases hb12 : b₁ = b₂; · subst hb12; exact ⟨S₁, σ₁, rfl⟩
    obtain ⟨h0, hcS⟩ := mem_S_of_not_mem_ran_normal hn (Ne.symm hb12) S₁ σ₁
      (hq ▸ not_mem_ran_normal hn a₂ b₂ S₂ σ₂)
    obtain ⟨Sb, σb, hsh⟩ := idempE_mul_rightFactor_shift hn hb12
    obtain ⟨Sc, hSc⟩ := perm0_mul_e0Prod hn σ₁ Sb
    refine ⟨S₁ ∪ Sc, σb * σ₁, ?_⟩
    rw [← show e0Prod hn S₁ * idempE hn (liftIdx hn (σ₁⁻¹ (idxOf hn h0))) = e0Prod hn S₁ by
      rw [e0Prod_mul_idempE, Finset.insert_eq_of_mem hcS]]
    simp only [mul_assoc]
    rw [← mul_assoc (idempE hn (liftIdx hn _)), ← perm0_mul_idempE, liftIdx_idxOf,
      mul_assoc (perm0 hn σ₁), hsh, mul_assoc (e0Prod hn Sb),
      ← mul_assoc (perm0 hn σ₁) (e0Prod hn Sb), hSc, ← mul_assoc (e0Prod hn S₁),
      ← mul_assoc (e0Prod hn S₁) (e0Prod hn Sc), e0Prod_mul_e0Prod,
      mul_assoc (e0Prod hn (S₁ ∪ Sc)), ← mul_assoc (perm0 hn σ₁), ← perm0_mul]
  rcases hb with ⟨S₁, σ₁, hq1'⟩; rw [hq1'] at hq ⊢
  have hmid : (evalHom n (e0Prod hn S₁ * perm0 hn σ₁)).val =
      (evalHom n (e0Prod hn S₂ * perm0 hn σ₂)).val := by
    have hcancel S σ : SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) a₂) *
        (evalHom n (leftFactor hn a₂ * e0Prod hn S * perm0 hn σ * rightFactor hn b₂)).val *
        SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) b₂) =
        (evalHom n (e0Prod hn S * perm0 hn σ)).val := by
      have hsw (x : Fin n) : SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) x) *
          SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) x) = 1 := by
        rw [← SymmetricInverseMonoid.ofPerm_mul, Equiv.swap_mul_self,
          SymmetricInverseMonoid.ofPerm_one]
      simp only [map_mul, val_mul, evalHom_leftFactor, evalHom_rightFactor, ← mul_assoc]
      rw [hsw a₂, one_mul]; simp only [mul_assoc]
      rw [hsw b₂, mul_one, ← evalHom_idempE hn (z0 hn), ← val_mul, ← map_mul, ← val_mul,
        ← map_mul, ← val_mul, ← map_mul, perm0_mul_idempE_z0, ← mul_assoc,
        idempE_z0_mul_e0Prod, map_mul, val_mul]
    have hval := congrArg (fun α : SingularSymmetricInverse n ↦
      SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) a₂) * α.val *
        SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) b₂)) hq
    rwa [hcancel S₁ σ₁, hcancel S₂ σ₂] at hval
  have hS : S₁ = S₂ := by
    ext c
    have hc_iff S σ : c ∈ S ↔ liftIdx hn c ∉ (evalHom n (e0Prod hn S * perm0 hn σ)).val.dom := by
      rw [map_mul, val_mul, evalHom_e0Prod, evalHom_perm0, SymmetricInverseMonoid.mem_dom_iff]
      simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
        SymmetricInverseMonoid.mem_toPEquiv_eGen_iff,
        SymmetricInverseMonoid.mem_toPEquiv_partialId_iff,
        SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff, Set.mem_compl_iff, Set.mem_image,
        Finset.mem_coe]
      refine ⟨fun hc ⟨_, _, ⟨_, ⟨_, rfl⟩, hc', rfl⟩, _⟩ ↦ hc' ⟨c, hc, rfl⟩,
        fun hnc ↦ by_contra fun hc ↦ hnc ⟨embedPerm hn σ (liftIdx hn c), liftIdx hn c,
          ⟨liftIdx hn c, ⟨(z0_ne_liftIdx hn c).symm, rfl⟩,
            fun ⟨d, hd, hdc⟩ ↦ hc (liftIdx_injective hn hdc ▸ hd), rfl⟩,
          liftIdx hn c, ⟨(z0_ne_liftIdx hn c).symm, rfl⟩, rfl⟩⟩
    rw [hc_iff S₁ σ₁, hmid, ← hc_iff S₂ σ₂]
  subst hS
  let τ : Equiv.Perm (Fin (n - 1)) := σ₂⁻¹ * σ₁
  have hσ₁ : σ₁ = σ₂ * τ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hsupp : τ.support ⊆ S₁ := fun c hc ↦ by_contra fun hcS ↦ by
    rw [Equiv.Perm.mem_support] at hc
    have hval := congrArg (fun γ : SymmetricInverseMonoid n ↦ γ.toPEquiv (liftIdx hn c)) hmid
    have hm1 : liftIdx hn (σ₁ c) ∈ (evalHom n (e0Prod hn S₁ * perm0 hn σ₁)).val.toPEquiv
        (liftIdx hn c) := by
      simp only [map_mul, val_mul, evalHom_e0Prod, evalHom_perm0,
        SymmetricInverseMonoid.mem_toPEquiv_mul_iff, SymmetricInverseMonoid.mem_toPEquiv_eGen_iff,
        SymmetricInverseMonoid.mem_toPEquiv_partialId_iff,
        SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff]
      exact ⟨liftIdx hn c, ⟨liftIdx hn c, ⟨(z0_ne_liftIdx hn c).symm, rfl⟩,
          fun ⟨d, hd, hdc⟩ ↦ hcS (liftIdx_injective hn hdc ▸ hd), rfl⟩,
        liftIdx hn c, ⟨(z0_ne_liftIdx hn c).symm, rfl⟩, (embedPerm_liftIdx hn σ₁ c).symm⟩
    rw [hval, map_mul, val_mul, evalHom_e0Prod, evalHom_perm0] at hm1
    simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
      SymmetricInverseMonoid.mem_toPEquiv_eGen_iff,
      SymmetricInverseMonoid.mem_toPEquiv_partialId_iff,
      SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff] at hm1
    rcases hm1 with ⟨_, ⟨_, ⟨_, rfl⟩, _, rfl⟩, _, ⟨_, rfl⟩, hσ⟩
    rw [embedPerm_liftIdx] at hσ; exact hc (by simp [τ, liftIdx_injective hn hσ])
  rw [hσ₁, perm0_mul, ← mul_assoc (leftFactor hn a₂ * e0Prod hn S₁),
    mul_assoc (leftFactor hn a₂) (e0Prod hn S₁) (perm0 hn τ),
    e0Prod_mul_perm0_of_support_subset hn hsupp, mul_assoc (leftFactor hn a₂)]

private lemma evalHom_surjective (n : ℕ) (hn : 2 ≤ n) : Function.Surjective (evalHom n) := by
  classical
  intro α
  obtain ⟨a, ha⟩ := Set.nonempty_compl.mpr α.dom_val_ne_univ
  obtain ⟨b, hb⟩ := Set.nonempty_compl.mpr (ran_val_ne_univ α)
  let α' : SymmetricInverseMonoid n := SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) a) *
    α.val * SymmetricInverseMonoid.ofPerm (Equiv.swap (z0 hn) b)
  have hmem' {u v : Fin n} : v ∈ α'.toPEquiv u ↔
      Equiv.swap (z0 hn) b v ∈ α.val.toPEquiv (Equiv.swap (z0 hn) a u) := by
    simp only [α', SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
      SymmetricInverseMonoid.mem_toPEquiv_ofPerm_iff]
    exact ⟨fun ⟨_, ⟨_, hzu, hzw⟩, hwv⟩ ↦ hzu ▸ hwv ▸ by simpa using hzw,
      fun h ↦ ⟨Equiv.swap (z0 hn) b v, ⟨Equiv.swap (z0 hn) a u, rfl, h⟩, by simp⟩⟩
  have hdom' (u : Fin n) : u ∈ α'.dom ↔ Equiv.swap (z0 hn) a u ∈ α.val.dom := by
    simp only [SymmetricInverseMonoid.mem_dom_iff, hmem']
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨y, hy⟩ ↦ ⟨Equiv.swap (z0 hn) b y, by simpa using hy⟩⟩
  have hran' (v : Fin n) : v ∈ α'.ran ↔ Equiv.swap (z0 hn) b v ∈ α.val.ran := by
    simp only [SymmetricInverseMonoid.mem_ran_iff, hmem']
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, hu⟩, fun ⟨x, hx⟩ ↦ ⟨Equiv.swap (z0 hn) a x, by simpa using hx⟩⟩
  have hz0_dom : z0 hn ∉ α'.dom := by simpa [hdom'] using ha
  have hz0_ran : z0 hn ∉ α'.ran := by simpa [hran'] using hb
  have hy0 {c : Fin (n - 1)} (hc : liftIdx hn c ∈ α'.dom) :
      (α'.toPEquiv (liftIdx hn c)).get hc ≠ z0 hn := fun hy ↦ hz0_ran
    (SymmetricInverseMonoid.mem_ran_iff.mpr
      ⟨liftIdx hn c, hy ▸ Option.mem_def.mpr (Option.some_get hc).symm⟩)
  let hbij : {c : Fin (n - 1) // liftIdx hn c ∈ α'.dom} ≃
      {d : Fin (n - 1) // liftIdx hn d ∈ α'.ran} :=
    Equiv.ofBijective (fun c ↦ ⟨idxOf hn (hy0 c.2), SymmetricInverseMonoid.mem_ran_iff.mpr
        ⟨liftIdx hn c.1, (liftIdx_idxOf hn (hy0 c.2)).symm ▸
          Option.mem_def.mpr (Option.some_get c.2).symm⟩⟩)
      ⟨fun c₁ c₂ hc ↦ Subtype.ext <| liftIdx_injective hn <| by
        have hv : (α'.toPEquiv (liftIdx hn c₁.1)).get c₁.2 =
            (α'.toPEquiv (liftIdx hn c₂.1)).get c₂.2 := by
          simpa only [Function.comp_apply, liftIdx_idxOf] using
            congrArg (liftIdx hn ∘ Subtype.val) hc
        exact α'.toPEquiv.inj (hv ▸ Option.mem_def.mpr (Option.some_get c₁.2).symm)
          (Option.mem_def.mpr (Option.some_get c₂.2).symm),
       fun ⟨d, hd⟩ ↦ by
        obtain ⟨x, hx⟩ := SymmetricInverseMonoid.mem_ran_iff.mp hd
        have hx0 : x ≠ z0 hn :=
          fun h ↦ hz0_dom (SymmetricInverseMonoid.mem_dom_iff.mpr ⟨liftIdx hn d, h ▸ hx⟩)
        refine ⟨⟨idxOf hn hx0, SymmetricInverseMonoid.mem_dom_iff.mpr ⟨liftIdx hn d,
          (liftIdx_idxOf hn hx0).symm ▸ hx⟩⟩, Subtype.ext <| liftIdx_injective hn ?_⟩
        rw [liftIdx_idxOf]; exact Option.some.inj ((Option.some_get _).trans
          (Option.mem_def.mp (by simpa only [liftIdx_idxOf] using hx)))⟩
  have hcardCompl : Fintype.card {c : Fin (n - 1) // liftIdx hn c ∉ α'.dom} =
      Fintype.card {d : Fin (n - 1) // liftIdx hn d ∉ α'.ran} := by
    have := Fintype.card_congr hbij
    have := Fintype.card_subtype_compl (fun c : Fin (n - 1) ↦ liftIdx hn c ∈ α'.dom)
    have := Fintype.card_subtype_compl (fun d : Fin (n - 1) ↦ liftIdx hn d ∈ α'.ran); omega
  let eCompl := Fintype.equivOfCardEq hcardCompl
  let f : Fin (n - 1) → Fin (n - 1) := fun c ↦
    if hc : liftIdx hn c ∈ α'.dom then (hbij ⟨c, hc⟩).1 else (eCompl ⟨c, hc⟩).1
  have hinj : Function.Injective f := fun c₁ c₂ hcc ↦ by
    by_cases h1 : liftIdx hn c₁ ∈ α'.dom <;> by_cases h2 : liftIdx hn c₂ ∈ α'.dom <;>
      simp only [f, h1, h2, ↓reduceDIte] at hcc
    · exact congrArg Subtype.val (hbij.injective (Subtype.ext hcc))
    · exact absurd (hbij ⟨c₁, h1⟩).2 (hcc ▸ (eCompl ⟨c₂, h2⟩).2)
    · exact absurd (hbij ⟨c₂, h2⟩).2 (hcc.symm ▸ (eCompl ⟨c₁, h1⟩).2)
    · exact congrArg Subtype.val (eCompl.injective (Subtype.ext hcc))
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  let S : Finset (Fin (n - 1)) := Finset.univ.filter (fun c ↦ liftIdx hn c ∉ α'.dom)
  have hσc {c : Fin (n - 1)} (hc : liftIdx hn c ∈ α'.dom) :
      liftIdx hn (σ c) = (α'.toPEquiv (liftIdx hn c)).get hc := by
    rw [show σ c = idxOf hn (hy0 hc) by
      dsimp only [σ, Equiv.coe_ofBijective, f, hbij]; split_ifs; rfl, liftIdx_idxOf]
  refine ⟨leftFactor hn a * e0Prod hn S * perm0 hn σ * rightFactor hn b,
    ext <| SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_⟩
  rw [mem_toPEquiv_normal_iff]; constructor
  · rintro ⟨hxa, hxS, rfl⟩
    have hu0 := (Equiv.swap (z0 hn) a).injective.ne_iff'
      (Equiv.swap_apply_right (z0 hn) a) |>.mpr hxa
    have hc : liftIdx hn (idxOf hn hu0) ∈ α'.dom := by_contra fun hnc ↦ hxS
      ⟨idxOf hn hu0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, liftIdx_idxOf hn hu0⟩
    rw [← Equiv.swap_apply_self (z0 hn) a x, ← hmem', Equiv.swap_apply_self,
      ← liftIdx_idxOf hn hu0, embedPerm_liftIdx, hσc hc]
    exact Option.mem_def.mpr (Option.some_get hc).symm
  · intro hy
    have hxa : x ≠ a := fun h ↦ ha (SymmetricInverseMonoid.mem_dom_iff.mpr ⟨y, h ▸ hy⟩)
    have hu0 := (Equiv.swap (z0 hn) a).injective.ne_iff'
      (Equiv.swap_apply_right (z0 hn) a) |>.mpr hxa
    have hc : liftIdx hn (idxOf hn hu0) ∈ α'.dom := by
      rw [hdom', liftIdx_idxOf, Equiv.swap_apply_self]
      exact SymmetricInverseMonoid.mem_dom_iff.mpr ⟨y, hy⟩
    refine ⟨hxa, fun ⟨d, hd, hdu⟩ ↦ ?_, ?_⟩
    · simp only [S, Finset.mem_coe, Finset.mem_filter] at hd
      exact hd.2 (hdu ▸ liftIdx_idxOf hn hu0 ▸ hc)
    · have hy' : Equiv.swap (z0 hn) b y ∈ α'.toPEquiv (liftIdx hn (idxOf hn hu0)) := by
        rw [hmem', liftIdx_idxOf, Equiv.swap_apply_self, Equiv.swap_apply_self]; exact hy
      have hget := (Option.some.inj ((Option.some_get hc).trans (Option.mem_def.mp hy'))).symm
      rw [← liftIdx_idxOf hn hu0, embedPerm_liftIdx, hσc hc, ← hget, Equiv.swap_apply_self]

end CoxeterReduction

/-- Canonical semigroup isomorphism between `PresentedSemigroup (singSymmInvRels n)` and
$\mathrm{Sing}(\mathcal{I}_n)$ for $n \ge 2$. -/
noncomputable def presentedMulEquiv (n : ℕ) (hn : 2 ≤ n) :
    PresentedSemigroup (singSymmInvRels n) ≃* SingularSymmetricInverse n :=
  MulEquiv.ofBijective (evalHom n) ⟨evalHom_injective n hn, evalHom_surjective n hn⟩

@[simp, grind =] lemma presentedMulEquiv_of (n : ℕ) (hn : 2 ≤ n) (g : SingSymmInvGen n) :
    presentedMulEquiv n hn (PresentedSemigroup.of (singSymmInvRels n) g) = singSymmInvEval n g := by
  simp [presentedMulEquiv, evalHom]

private lemma lift_singSymmInvEval_eq_comp {n : ℕ} (hn : 2 ≤ n)
    (w : FreeSemigroup (SingSymmInvGen n)) :
    FreeSemigroup.lift (singSymmInvEval n) w =
      presentedMulEquiv n hn (PresentedSemigroup.mk (singSymmInvRels n) w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 g => rw [FreeSemigroup.lift_of, PresentedSemigroup.mk_of, presentedMulEquiv_of]
  | ih2 g _ _ ih => simp only [map_mul, PresentedSemigroup.mk_of, presentedMulEquiv_of, ih]; rfl

@[simp, grind =] lemma presentedMulEquiv_apply (n : ℕ) (hn : 2 ≤ n)
    (w : FreeSemigroup (SingSymmInvGen n)) :
    presentedMulEquiv n hn (PresentedSemigroup.mk (singSymmInvRels n) w) =
      FreeSemigroup.lift (singSymmInvEval n) w :=
  (lift_singSymmInvEval_eq_comp hn w).symm

/-- Surjectivity of `FreeSemigroup.lift (singSymmInvEval n)` onto $\mathrm{Sing}(\mathcal{I}_n)$
for $n \ge 2$. -/
theorem surjective_lift_singSymmInvEval (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (FreeSemigroup.lift (singSymmInvEval n)) := fun α ↦ by
  obtain ⟨q, rfl⟩ := (presentedMulEquiv n hn).surjective α
  obtain ⟨w, rfl⟩ := PresentedSemigroup.surjective_mk (singSymmInvRels n) q
  exact ⟨w, lift_singSymmInvEval_eq_comp hn w⟩

/-- Kernel characterization of East's presentation of $\mathrm{Sing}(\mathcal{I}_n)$ ($n \ge 2$). -/
theorem lift_singSymmInvEval_eq_iff (n : ℕ) (hn : 2 ≤ n)
    (u v : FreeSemigroup (SingSymmInvGen n)) :
    FreeSemigroup.lift (singSymmInvEval n) u = FreeSemigroup.lift (singSymmInvEval n) v ↔
      SemigroupPresentation.con (singSymmInvRels n) u v := by
  rw [lift_singSymmInvEval_eq_comp hn, lift_singSymmInvEval_eq_comp hn,
    ← PresentedSemigroup.mk_eq_mk_iff]
  exact ⟨fun h ↦ (presentedMulEquiv n hn).injective h, congrArg (presentedMulEquiv n hn)⟩

/-- For $n \ge 2$, `PresentedSemigroup (singSymmInvRels n)` is nontrivial. -/
theorem presentedSemigroup_nontrivial_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    Nontrivial (PresentedSemigroup (singSymmInvRels n)) :=
  let _ := nontrivial_of_two_le hn; (presentedMulEquiv n hn).symm.injective.nontrivial

/-- Distinct ordered pairs $(i, j)$ and $(j, i)$ represent distinct elements in
`PresentedSemigroup (singSymmInvRels n)`. -/
theorem of_singSymmInvRels_ne_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    PresentedSemigroup.of (singSymmInvRels n) ⟨i, j, hij⟩ ≠
      PresentedSemigroup.of (singSymmInvRels n) ⟨j, i, hij.symm⟩ := fun h ↦ by
  have hd := congrArg (fun q ↦ (evalHom n q).val.dom) h
  change (fGen i j hij).val.dom = (fGen j i hij.symm).val.dom at hd
  rw [dom_fGen, dom_fGen] at hd; exact hij (Set.singleton_injective (compl_injective hd))

end EastPresentation
end SingularSymmetricInverse

end PaperLib
