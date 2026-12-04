module

public import PaperLib.GroupTheory.GroupAction.TruncatedTree
public import Mathlib.Algebra.Module.Pi
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Wreath-Product Sign Homomorphisms, Iterated Even and Alternating Subgroups, and Block Hyperplanes

This module develops the wreath-product sign homomorphism, recursively defined iterated alternating
and even subgroups of finite-depth truncated regular rooted tree automorphisms
`TruncatedTreeAut (Fin d) n`, their index/cardinality formulas, transition kernels, and the
$\mathbb{F}_2$ block-hyperplane generation theorem used in iterated wreath-product inductions:

1. **First-level sign, wreath-product sign, and parity comparison**:
   - `TruncatedTreeAut.firstLevelSign`: the root-level sign character
     $\mathrm{sgn}_1 : \mathrm{Aut}((\mathrm{Fin}\,d)^{[n+1]}) \to \{\pm 1\}$.
   - `TruncatedTreeAut.wreathSignLevelTwo` and `TruncatedTreeAut.wreathSign`: the depth-$2$
     wreath-product sign homomorphism
     $\mathrm{sgn}_2(g) = \mathrm{sgn}_1(g) \prod_{x \in \mathrm{Fin}\,d} \mathrm{sgn}_1(g|_x)$
     and its pullback to arbitrary depth $n + 2$.
   - `TruncatedTreeAut.sign_bottomHom_two`,
     `TruncatedTreeAut.wreathSignLevelTwo_eq_sign_bottomHom_of_odd`,
     `TruncatedTreeAut.wreathSignLevelTwo_eq_firstLevelSign_mul_sign_bottomHom_of_even`, and
     `TruncatedTreeAut.exists_wreathSignLevelTwo_ne_sign_bottomHom_of_even`: exact comparison
     between $\mathrm{sgn}_2$ and $\mathrm{sgn} \circ \mathrm{bottomHom}$ on
     $\mathrm{Aut}((\mathrm{Fin}\,d)^{[2]})$.
2. **Wreath-lift subgroups, iterated alternating subgroups $[A_d]^n$, and iterated even subgroups
   $E_{d,n}$**:
   - `TruncatedTreeAut.wreathLiftSubgroup` and `TruncatedTreeAut.wreathLiftSubgroupMulEquiv`:
     canonical subgroup $H \wr Q \le \mathrm{Aut}(X^{[n+1]})$ isomorphic to
     `TauCeti.PermSubgroupWreathProduct H X Q`.
   - `TruncatedTreeAut.iteratedAltSubgroup` ($[A_d]^n$) and `TruncatedTreeAut.iteratedEvenSubgroup`
     ($E_{d,n}$), with inclusion `iteratedAltSubgroup_le_iteratedEvenSubgroup`, exact index and
     cardinality formulas, and concrete witnesses.
3. **Transition compatibility and single-step kernels**:
   - `TruncatedTreeAut.castSucc_map_iteratedAltSubgroup` and
     `TruncatedTreeAut.castSucc_map_iteratedEvenSubgroup`.
   - `TruncatedTreeAut.fiberPerm` and `TruncatedTreeAut.kerCastSuccMulEquiv`: canonical
     identification $\ker(\mathrm{castSucc}_n) \simeq^* (X^n \to \mathrm{Sym}(X))$, together with
     explicit characterizations of $[A_d]^{n+1} \cap \ker(\mathrm{castSucc}_n)$ and
     $E_{d,n+2} \cap \ker(\mathrm{castSucc}_{n+1})$.
4. **$\mathbb{F}_2$ block-hyperplane generation**:
   - `TruncatedTreeAut.blockZeroSumSubmodule`, `TruncatedTreeAut.IsBlockSelection`,
     `TruncatedTreeAut.blockIndicator`,
     `TruncatedTreeAut.span_blockSelection_eq_blockZeroSumSubmodule`, and
     `TruncatedTreeAut.card_blockZeroSumSubmodule`.

## Main declarations

- `TruncatedTreeAut.firstLevelSign`, `TruncatedTreeAut.wreathSignLevelTwo`,
  `TruncatedTreeAut.wreathSign`, `TruncatedTreeAut.sign_bottomHom_two`,
  `TruncatedTreeAut.wreathSignLevelTwo_eq_sign_bottomHom_of_odd`,
  `TruncatedTreeAut.wreathSignLevelTwo_eq_firstLevelSign_mul_sign_bottomHom_of_even`,
  `TruncatedTreeAut.exists_wreathSignLevelTwo_ne_sign_bottomHom_of_even`
- `TruncatedTreeAut.wreathLiftSubgroup`, `TruncatedTreeAut.wreathLiftSubgroupMulEquiv`,
  `TruncatedTreeAut.card_wreathLiftSubgroup`, `TruncatedTreeAut.index_wreathLiftSubgroup`,
  `TruncatedTreeAut.iteratedAltSubgroup`, `TruncatedTreeAut.iteratedEvenSubgroup`,
  `TruncatedTreeAut.iteratedAltSubgroup_le_iteratedEvenSubgroup`,
  `TruncatedTreeAut.index_iteratedAltSubgroup`, `TruncatedTreeAut.card_iteratedAltSubgroup`,
  `TruncatedTreeAut.index_iteratedEvenSubgroup`, `TruncatedTreeAut.card_iteratedEvenSubgroup`,
  `TruncatedTreeAut.oddSwapLift`
- `TruncatedTreeAut.castSucc_map_iteratedAltSubgroup`,
  `TruncatedTreeAut.castSucc_map_iteratedEvenSubgroup`, `TruncatedTreeAut.fiberPerm`,
  `TruncatedTreeAut.kerCastSuccMulEquiv`,
  `TruncatedTreeAut.mem_iteratedAltSubgroup_of_castSucc_eq_one_iff`,
  `TruncatedTreeAut.mem_iteratedEvenSubgroup_of_castSucc_eq_one_iff`
- `TruncatedTreeAut.blockZeroSumSubmodule`, `TruncatedTreeAut.IsBlockSelection`,
  `TruncatedTreeAut.blockIndicator`,
  `TruncatedTreeAut.span_blockSelection_eq_blockZeroSumSubmodule`,
  `TruncatedTreeAut.card_blockZeroSumSubmodule`
-/

@[expose] public section

namespace TruncatedTreeAut

/-! ### 1. First-Level Sign, Wreath-Product Sign, and Depth-2 Parity Comparison -/

section WreathSignHomomorphisms

/-- Compatibility of `firstLevelPerm` with transition homomorphisms `castLE`. -/
@[simp, grind =]
theorem firstLevelPerm_castLE {X : Type*} {n₁ n₂ : ℕ} (h : n₁ + 1 ≤ n₂ + 1)
    (g : TruncatedTreeAut X (n₂ + 1)) :
    (castLE h g).firstLevelPerm = g.firstLevelPerm := rfl

/-- Compatibility of `firstLevelPerm` with `castSucc`. -/
@[simp, grind =]
theorem firstLevelPerm_castSucc {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 2)) :
    (castSucc (n + 1) g).firstLevelPerm = g.firstLevelPerm := rfl

/-- Compatibility of `restrictLetter` with `castSucc`. -/
@[simp, grind =]
theorem castSucc_restrictLetter {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 2)) (x : X) :
    castSucc n (g.restrictLetter x) = (castSucc (n + 1) g).restrictLetter x :=
  castLE_restrictLetter (Nat.le_succ n) g x

/-- Action of `bottomHom` on a cons vector `x ::ᵥ w`. -/
theorem bottomHom_cons {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 1))
    (x : X) (w : List.Vector X n) :
    bottomHom g (x ::ᵥ w) = g.firstLevelPerm x ::ᵥ bottomHom (g.restrictLetter x) w := by
  obtain ⟨h, rfl⟩ := TreeAut.truncHom_surjective (n + 1) g
  refine List.Vector.eq _ _ ?_
  rw [bottomHom_truncHom, firstLevelPerm_truncHom, truncHom_restrictLetter, bottomHom_truncHom]
  exact h.apply_cons x w.toList

/-- First-level sign homomorphism $\mathrm{sgn}_1 : \mathrm{Aut}((\mathrm{Fin}\,d)^{[n+1]}) \to
\mathbb{Z}^\times$ composing `Equiv.Perm.sign` with `firstLevelHom n`. -/
noncomputable def firstLevelSign {d n : ℕ} : TruncatedTreeAut (Fin d) (n + 1) →* ℤˣ :=
  Equiv.Perm.sign.comp (firstLevelHom n)

/-- Definitional unfolding of `firstLevelSign`. -/
theorem firstLevelSign_def {d n : ℕ} :
    firstLevelSign (d := d) (n := n) = Equiv.Perm.sign.comp (firstLevelHom n) := rfl

/-- Evaluation of `firstLevelSign g` as `Equiv.Perm.sign g.firstLevelPerm`. -/
@[simp, grind =]
theorem firstLevelSign_apply {d n : ℕ} (g : TruncatedTreeAut (Fin d) (n + 1)) :
    firstLevelSign g = Equiv.Perm.sign g.firstLevelPerm := rfl

/-- `firstLevelSign` of a wreath constructor `wreathMk σ f` is `Equiv.Perm.sign σ`. -/
@[grind =]
theorem firstLevelSign_wreathMk {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (f : Fin d → TruncatedTreeAut (Fin d) n) :
    firstLevelSign (wreathMk σ f) = Equiv.Perm.sign σ := by
  simp [firstLevelSign_apply]

/-- `firstLevelSign` is invariant under `castLE`. -/
@[simp, grind =]
theorem firstLevelSign_castLE {d n₁ n₂ : ℕ} (h : n₁ + 1 ≤ n₂ + 1)
    (g : TruncatedTreeAut (Fin d) (n₂ + 1)) :
    firstLevelSign (castLE h g) = firstLevelSign g := rfl

/-- `firstLevelSign` is invariant under `castSucc`. -/
@[simp, grind =]
theorem firstLevelSign_castSucc {d n : ℕ} (g : TruncatedTreeAut (Fin d) (n + 2)) :
    firstLevelSign (castSucc (n + 1) g) = firstLevelSign g := rfl

/-- Depth-$2$ wreath-product sign homomorphism
$\mathrm{sgn}_2 : \mathrm{Aut}((\mathrm{Fin}\,d)^{[2]}) \to \mathbb{Z}^\times$ sending
$g = ((\sigma_x)_{x \in \mathrm{Fin}\,d}, \tau)$ to
$\mathrm{sgn}(\tau) \prod_{x \in \mathrm{Fin}\,d} \mathrm{sgn}(\sigma_x)$. -/
noncomputable def wreathSignLevelTwo (d : ℕ) : TruncatedTreeAut (Fin d) 2 →* ℤˣ where
  toFun g := firstLevelSign g * ∏ x : Fin d, firstLevelSign (g.restrictLetter x)
  map_one' := by simp
  map_mul' p q := by
    simp only [map_mul, restrictLetter_mul, Finset.prod_mul_distrib]
    have hperm : (∏ x : Fin d, firstLevelSign (p.restrictLetter (q.firstLevelPerm x))) =
        ∏ y : Fin d, firstLevelSign (p.restrictLetter y) :=
      Fintype.prod_equiv q.firstLevelPerm _ _ (fun _ ↦ rfl)
    rw [hperm, mul_mul_mul_comm]

/-- Definitional unfolding of `wreathSignLevelTwo d g`. -/
theorem wreathSignLevelTwo_def (d : ℕ) (g : TruncatedTreeAut (Fin d) 2) :
    wreathSignLevelTwo d g =
      firstLevelSign g * ∏ x : Fin d, firstLevelSign (g.restrictLetter x) := rfl

/-- Evaluation of `wreathSignLevelTwo d g`. -/
@[simp, grind =]
theorem wreathSignLevelTwo_apply (d : ℕ) (g : TruncatedTreeAut (Fin d) 2) :
    wreathSignLevelTwo d g =
      firstLevelSign g * ∏ x : Fin d, firstLevelSign (g.restrictLetter x) := rfl

/-- `wreathSignLevelTwo d` on a wreath constructor `wreathMk σ f`. -/
@[grind =]
theorem wreathSignLevelTwo_wreathMk (d : ℕ) (σ : Equiv.Perm (Fin d))
    (f : Fin d → TruncatedTreeAut (Fin d) 1) :
    wreathSignLevelTwo d (wreathMk σ f) =
      Equiv.Perm.sign σ * ∏ x : Fin d, firstLevelSign (f x) := by
  simp

/-- Wreath-product sign homomorphism at depth $n + 2$, defined by pulling back
`wreathSignLevelTwo d` along `castLE`. -/
noncomputable def wreathSign (d n : ℕ) : TruncatedTreeAut (Fin d) (n + 2) →* ℤˣ :=
  (wreathSignLevelTwo d).comp (castLE (Nat.le_add_left 2 n))

/-- Definitional unfolding of `wreathSign d n`. -/
theorem wreathSign_def (d n : ℕ) :
    wreathSign d n = (wreathSignLevelTwo d).comp (castLE (Nat.le_add_left 2 n)) := rfl

/-- At $n = 0$, `wreathSign d 0` coincides with `wreathSignLevelTwo d`. -/
@[simp, grind =]
theorem wreathSign_zero (d : ℕ) : wreathSign d 0 = wreathSignLevelTwo d := by
  ext g
  simp [wreathSign_def]

/-- Evaluation of `wreathSign d n g` directly in terms of `firstLevelSign` and `restrictLetter`. -/
@[simp, grind =]
theorem wreathSign_apply (d n : ℕ) (g : TruncatedTreeAut (Fin d) (n + 2)) :
    wreathSign d n g =
      firstLevelSign g * ∏ x : Fin d, firstLevelSign (g.restrictLetter x) := by
  rw [wreathSign_def, MonoidHom.comp_apply, wreathSignLevelTwo_apply, firstLevelSign_castLE]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← castLE_restrictLetter (Nat.le_add_left 1 n) g x, firstLevelSign_castLE]

/-- `wreathSign` is compatible with `castLE` on depths $\ge 2$. -/
@[grind =]
theorem wreathSign_castLE {d n₁ n₂ : ℕ} (h : n₁ + 2 ≤ n₂ + 2)
    (g : TruncatedTreeAut (Fin d) (n₂ + 2)) :
    wreathSign d n₁ (castLE h g) = wreathSign d n₂ g := by
  simp [wreathSign_def]

/-- `wreathSign` is invariant under `castSucc`. -/
@[grind =]
theorem wreathSign_castSucc (d n : ℕ) (g : TruncatedTreeAut (Fin d) (n + 3)) :
    wreathSign d n (castSucc (n + 2) g) = wreathSign d (n + 1) g := by
  simp [wreathSign_def, castSucc_def]

/-- For $d \ge 2$, `wreathSign d n` is surjective onto $\mathbb{Z}^\times$. -/
theorem wreathSign_surjective {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Function.Surjective (wreathSign d n) := by
  intro ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one _⟩
  · let x₀ : Fin d := ⟨0, by omega⟩
    let x₁ : Fin d := ⟨1, by omega⟩
    refine ⟨wreathMk (Equiv.swap x₀ x₁) 1, ?_⟩
    have hne : x₀ ≠ x₁ := by simp [x₀, x₁]
    simp [Equiv.Perm.sign_swap hne]

/-- For $d \ge 2$, `wreathSignLevelTwo d` is surjective onto $\mathbb{Z}^\times$. -/
theorem wreathSignLevelTwo_surjective {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (wreathSignLevelTwo d) := by
  simpa using wreathSign_surjective hd 0

@[simps]
private def vectorTwoEquivProd (X : Type*) : List.Vector X 2 ≃ X × X where
  toFun v := (v.head, v.tail.head)
  invFun p := p.1 ::ᵥ p.2 ::ᵥ .nil
  left_inv v := by
    obtain ⟨x, v₁, rfl⟩ := List.Vector.exists_eq_cons v
    obtain ⟨y, v₂, rfl⟩ := List.Vector.exists_eq_cons v₁
    rw [Subsingleton.elim v₂ .nil]
    rfl
  right_inv _ := rfl

private def swapOnSet {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a b : α) (s : Finset β) : Equiv.Perm (α × β) where
  toFun p := if p.2 ∈ s then (Equiv.swap a b p.1, p.2) else p
  invFun p := if p.2 ∈ s then (Equiv.swap a b p.1, p.2) else p
  left_inv := fun ⟨x, y⟩ ↦ by by_cases h : y ∈ s <;> simp [h]
  right_inv := fun ⟨x, y⟩ ↦ by by_cases h : y ∈ s <;> simp [h]

private theorem sign_swapOnSet {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {a b : α} (hab : a ≠ b) (s : Finset β) :
    Equiv.Perm.sign (swapOnSet a b s) = (-1 : ℤˣ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : swapOnSet a b (∅ : Finset β) = 1 := by ext ⟨x, y⟩ <;> simp [swapOnSet]
    rw [h1, map_one, Finset.card_empty, pow_zero]
  | insert z t hz ih =>
    have hmul : swapOnSet a b (insert z t) = Equiv.swap (a, z) (b, z) * swapOnSet a b t := by
      apply Equiv.ext
      rintro ⟨x, y⟩
      rw [Equiv.Perm.mul_apply]
      by_cases hyz : y = z
      · subst hyz
        have ht : swapOnSet a b t (x, y) = (x, y) := by simp [swapOnSet, hz]
        rw [ht]
        change (if y ∈ insert y t then (Equiv.swap a b x, y) else (x, y)) =
          Equiv.swap (a, y) (b, y) (x, y)
        simp only [Finset.mem_insert_self, ↓reduceIte]
        by_cases hxa : x = a
        · subst hxa; simp
        · by_cases hxb : x = b
          · subst hxb; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne (by simp [hxa]) (by simp [hxb])]
      · have hne : ∀ u : α, (u, y) ≠ (a, z) ∧ (u, y) ≠ (b, z) :=
          fun _ ↦ ⟨fun h ↦ hyz (congrArg Prod.snd h), fun h ↦ hyz (congrArg Prod.snd h)⟩
        by_cases hyt : y ∈ t
        · simp [swapOnSet, hyz, hyt, Equiv.swap_apply_of_ne_of_ne (hne _).1 (hne _).2]
        · simp [swapOnSet, hyz, hyt, Equiv.swap_apply_of_ne_of_ne (hne _).1 (hne _).2]
    rw [hmul, map_mul, ih, Equiv.Perm.sign_swap (by simp [hab]), Finset.card_insert_of_notMem hz,
      pow_succ']

private theorem sign_prodCongrLeft {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Equiv.Perm α) :
    Equiv.Perm.sign (Equiv.prodCongr σ (Equiv.refl β)) =
      (Equiv.Perm.sign σ) ^ Fintype.card β := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : Equiv.prodCongr (Equiv.refl α) (Equiv.refl β) = 1 := by ext ⟨a, b⟩ <;> rfl
    change Equiv.Perm.sign (Equiv.prodCongr (Equiv.refl α) (Equiv.refl β)) = _
    rw [h1, map_one, map_one, one_pow]
  | swap_mul f a b hab ih =>
    have hmul : Equiv.prodCongr (Equiv.swap a b * f) (Equiv.refl β) =
        Equiv.prodCongr (Equiv.swap a b) (Equiv.refl β) * Equiv.prodCongr f (Equiv.refl β) := by
      ext ⟨x, y⟩ <;> rfl
    have hswap : Equiv.prodCongr (Equiv.swap a b) (Equiv.refl β) =
        swapOnSet a b (Finset.univ : Finset β) := by ext ⟨x, y⟩ <;> simp [swapOnSet]
    rw [hmul, map_mul, ih, hswap, sign_swapOnSet hab, Finset.card_univ, map_mul, mul_pow,
      Equiv.Perm.sign_swap hab]

private def fiberEmbedPerm {α β : Type*} [DecidableEq α] (a : α) (τ : Equiv.Perm β) :
    Equiv.Perm (α × β) where
  toFun p := if p.1 = a then (a, τ p.2) else p
  invFun p := if p.1 = a then (a, τ⁻¹ p.2) else p
  left_inv := fun ⟨x, y⟩ ↦ by by_cases h : x = a <;> simp [h]
  right_inv := fun ⟨x, y⟩ ↦ by by_cases h : x = a <;> simp [h]

private theorem sign_fiberEmbedPerm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a : α) (τ : Equiv.Perm β) :
    Equiv.Perm.sign (fiberEmbedPerm a τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : fiberEmbedPerm a (1 : Equiv.Perm β) = 1 := by
      ext ⟨x, y⟩ <;> by_cases h : x = a <;> simp [fiberEmbedPerm, h]
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    have hmul : fiberEmbedPerm a (Equiv.swap x y * f) =
        Equiv.swap (a, x) (a, y) * fiberEmbedPerm a f := by
      apply Equiv.ext
      rintro ⟨u, v⟩
      rw [Equiv.Perm.mul_apply]
      by_cases h : u = a
      · subst h
        have hfv : fiberEmbedPerm u f (u, v) = (u, f v) := by simp [fiberEmbedPerm]
        rw [hfv]
        change (if u = u then (u, Equiv.swap x y (f v)) else (u, v)) =
          Equiv.swap (u, x) (u, y) (u, f v)
        simp only [↓reduceIte]
        by_cases hvx : f v = x
        · simp [hvx]
        · by_cases hvy : f v = y
          · simp [hvy]
          · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy,
              Equiv.swap_apply_of_ne_of_ne (by simp [hvx]) (by simp [hvy])]
      · have hne : (u, v) ≠ (a, x) ∧ (u, v) ≠ (a, y) :=
          ⟨fun eq ↦ h (congrArg Prod.fst eq), fun eq ↦ h (congrArg Prod.fst eq)⟩
        simp [fiberEmbedPerm, h, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
    rw [hmul, map_mul, ih, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (by simp [hxy])]

private def fiberwiseOnSet {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Equiv.Perm β) : Equiv.Perm (α × β) where
  toFun p := if p.1 ∈ s then (p.1, f p.1 p.2) else p
  invFun p := if p.1 ∈ s then (p.1, (f p.1)⁻¹ p.2) else p
  left_inv := fun ⟨x, y⟩ ↦ by by_cases h : x ∈ s <;> simp [h]
  right_inv := fun ⟨x, y⟩ ↦ by by_cases h : x ∈ s <;> simp [h]

private theorem sign_fiberwiseOnSet {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (s : Finset α) (f : α → Equiv.Perm β) :
    Equiv.Perm.sign (fiberwiseOnSet s f) = ∏ a ∈ s, Equiv.Perm.sign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : fiberwiseOnSet (∅ : Finset α) f = 1 := by ext ⟨x, y⟩ <;> simp [fiberwiseOnSet]
    rw [h1, map_one, Finset.prod_empty]
  | insert a t ha ih =>
    have hmul : fiberwiseOnSet (insert a t) f = fiberEmbedPerm a (f a) * fiberwiseOnSet t f := by
      apply Equiv.ext
      rintro ⟨x, y⟩
      rw [Equiv.Perm.mul_apply]
      by_cases hxa : x = a
      · subst hxa; simp [fiberwiseOnSet, fiberEmbedPerm, ha]
      · by_cases hxt : x ∈ t <;> simp [fiberwiseOnSet, fiberEmbedPerm, hxa, hxt]
    rw [hmul, map_mul, ih, sign_fiberEmbedPerm, Finset.prod_insert ha]

private theorem units_pow_eq_one_of_even (u : ℤˣ) {m : ℕ} (hm : Even m) : u ^ m = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [← two_mul, pow_mul]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Exact leaf-permutation sign formula on $\mathrm{Aut}((\mathrm{Fin}\,d)^{[2]})$:
$\mathrm{sgn}(\mathrm{bottomHom}(g)) = \mathrm{sgn}_1(g)^d \prod_{x \in \mathrm{Fin}\,d}
\mathrm{sgn}_1(g|_x)$. -/
theorem sign_bottomHom_two (d : ℕ) (g : TruncatedTreeAut (Fin d) 2) :
    Equiv.Perm.sign (bottomHom g) =
      (firstLevelSign g) ^ d * ∏ x : Fin d, firstLevelSign (g.restrictLetter x) := by
  have hdecomp : g = wreathMk g.firstLevelPerm 1 * wreathMk 1 g.restrictLetter := by
    rw [wreathMk_mul, mul_one]
    simp
  have hcongr : ∀ p : TruncatedTreeAut (Fin d) 2,
      Equiv.Perm.sign (bottomHom p) =
        Equiv.Perm.sign ((vectorTwoEquivProd (Fin d)).permCongr (bottomHom p)) :=
    fun p ↦ (Equiv.Perm.sign_permCongr _ _).symm
  have hleft : (vectorTwoEquivProd (Fin d)).permCongr
      (bottomHom (wreathMk g.firstLevelPerm (1 : Fin d → TruncatedTreeAut (Fin d) 1))) =
      Equiv.prodCongr g.firstLevelPerm (Equiv.refl (Fin d)) := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    simp only [Equiv.permCongr_apply, vectorTwoEquivProd_symm_apply, vectorTwoEquivProd_apply,
      Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
    rw [bottomHom_cons, firstLevelPerm_wreathMk, restrictLetter_wreathMk, Pi.one_apply, map_one,
      Equiv.Perm.one_apply]
    rfl
  have hright : (vectorTwoEquivProd (Fin d)).permCongr
      (bottomHom (wreathMk (1 : Equiv.Perm (Fin d)) g.restrictLetter)) =
      fiberwiseOnSet Finset.univ (fun x : Fin d ↦ (g.restrictLetter x).firstLevelPerm) := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    simp only [Equiv.permCongr_apply, vectorTwoEquivProd_symm_apply, vectorTwoEquivProd_apply,
      fiberwiseOnSet, Finset.mem_univ, ↓reduceIte]
    rw [bottomHom_cons, firstLevelPerm_wreathMk, restrictLetter_wreathMk, Equiv.Perm.one_apply,
      bottomHom_cons]
    rfl
  calc
    Equiv.Perm.sign (bottomHom g)
        = Equiv.Perm.sign (bottomHom (wreathMk g.firstLevelPerm 1)) *
            Equiv.Perm.sign (bottomHom (wreathMk 1 g.restrictLetter)) := by
          conv_lhs => rw [hdecomp]
          rw [map_mul, map_mul]
    _ = Equiv.Perm.sign ((vectorTwoEquivProd (Fin d)).permCongr
          (bottomHom (wreathMk g.firstLevelPerm 1))) *
          Equiv.Perm.sign ((vectorTwoEquivProd (Fin d)).permCongr
            (bottomHom (wreathMk 1 g.restrictLetter))) := by rw [← hcongr, ← hcongr]
    _ = (firstLevelSign g) ^ d * ∏ x : Fin d, firstLevelSign (g.restrictLetter x) := by
          rw [hleft, hright, sign_prodCongrLeft, sign_fiberwiseOnSet, Fintype.card_fin]
          rfl

/-- Exact comparison between `Equiv.Perm.sign (bottomHom g)` and `wreathSignLevelTwo d g`:
$\mathrm{sgn}(\mathrm{bottomHom}(g)) = \mathrm{sgn}_1(g)^{d+1} \cdot \mathrm{sgn}_2(g)$. -/
theorem sign_bottomHom_two_eq_mul_wreathSignLevelTwo (d : ℕ) (g : TruncatedTreeAut (Fin d) 2) :
    Equiv.Perm.sign (bottomHom g) =
      (firstLevelSign g) ^ (d + 1) * wreathSignLevelTwo d g := by
  rw [sign_bottomHom_two, wreathSignLevelTwo_apply, pow_succ]
  have hsq : (firstLevelSign g) * (firstLevelSign g) = 1 := by
    rcases Int.units_eq_one_or (firstLevelSign g) with h | h <;> simp [h]
  calc
    (firstLevelSign g) ^ d * ∏ x : Fin d, firstLevelSign (g.restrictLetter x)
        = (firstLevelSign g) ^ d * ((firstLevelSign g) * (firstLevelSign g)) *
            ∏ x : Fin d, firstLevelSign (g.restrictLetter x) := by rw [hsq, mul_one]
    _ = (firstLevelSign g) ^ d * firstLevelSign g *
          (firstLevelSign g * ∏ x : Fin d, firstLevelSign (g.restrictLetter x)) := by
        simp only [mul_assoc]

/-- When $d$ is odd, the wreath-product sign $\mathrm{sgn}_2$ on
$\mathrm{Aut}((\mathrm{Fin}\,d)^{[2]})$ agrees with $\mathrm{sgn} \circ \mathrm{bottomHom}$. -/
theorem wreathSignLevelTwo_eq_sign_bottomHom_of_odd {d : ℕ} (hd : Odd d)
    (g : TruncatedTreeAut (Fin d) 2) :
    wreathSignLevelTwo d g = Equiv.Perm.sign (bottomHom g) := by
  rw [sign_bottomHom_two_eq_mul_wreathSignLevelTwo,
    units_pow_eq_one_of_even (firstLevelSign g) hd.add_one, one_mul]

/-- When $d$ is even,
$\mathrm{sgn}_2(g) = \mathrm{sgn}_1(g) \cdot \mathrm{sgn}(\mathrm{bottomHom}(g))$
for every $g \in \mathrm{Aut}((\mathrm{Fin}\,d)^{[2]})$. -/
theorem wreathSignLevelTwo_eq_firstLevelSign_mul_sign_bottomHom_of_even {d : ℕ} (hd : Even d)
    (g : TruncatedTreeAut (Fin d) 2) :
    wreathSignLevelTwo d g = firstLevelSign g * Equiv.Perm.sign (bottomHom g) := by
  rw [sign_bottomHom_two, wreathSignLevelTwo_apply,
    units_pow_eq_one_of_even (firstLevelSign g) hd, one_mul]

/-- For every even $d \ge 2$, the wreath-product sign $\mathrm{sgn}_2$ disagrees with
$\mathrm{sgn} \circ \mathrm{bottomHom}$ on $\mathrm{Aut}((\mathrm{Fin}\,d)^{[2]})$. -/
theorem exists_wreathSignLevelTwo_ne_sign_bottomHom_of_even {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d) :
    ∃ g : TruncatedTreeAut (Fin d) 2,
      wreathSignLevelTwo d g ≠ Equiv.Perm.sign (bottomHom g) := by
  let x₀ : Fin d := ⟨0, by omega⟩
  let x₁ : Fin d := ⟨1, by omega⟩
  have hne : x₀ ≠ x₁ := by simp [x₀, x₁]
  refine ⟨wreathMk (Equiv.swap x₀ x₁) 1, ?_⟩
  rw [wreathSignLevelTwo_eq_firstLevelSign_mul_sign_bottomHom_of_even hd]
  have hsign : firstLevelSign (wreathMk (Equiv.swap x₀ x₁)
      (1 : Fin d → TruncatedTreeAut (Fin d) 1)) = -1 := by
    simp [Equiv.Perm.sign_swap hne]
  rw [hsign]
  rcases Int.units_eq_one_or
      (Equiv.Perm.sign (bottomHom (wreathMk (Equiv.swap x₀ x₁)
        (1 : Fin d → TruncatedTreeAut (Fin d) 1)))) with h | h <;> simp [h]

end WreathSignHomomorphisms

/-! ### 2. Wreath-Lift Subgroups, $[A_d]^n$, and $E_{d,n}$ -/

section IteratedWreathSubgroups

/-- Wreath-lift subgroup $H \wr Q \le \mathrm{Aut}(X^{[n+1]})$ consisting of automorphisms whose
first-level permutation lies in $Q \le \mathrm{Sym}(X)$ and whose single-letter sections all lie
in $H \le \mathrm{Aut}(X^{[n]})$. -/
def wreathLiftSubgroup {X : Type*} {n : ℕ} (H : Subgroup (TruncatedTreeAut X n))
    (Q : Subgroup (Equiv.Perm X)) : Subgroup (TruncatedTreeAut X (n + 1)) where
  carrier := {g | g.firstLevelPerm ∈ Q ∧ ∀ x : X, g.restrictLetter x ∈ H}
  one_mem' := ⟨Q.one_mem, fun _ ↦ by simp⟩
  mul_mem' := fun {p q} hp hq ↦
    ⟨by simpa using Q.mul_mem hp.1 hq.1,
     fun x ↦ by simpa using H.mul_mem (hp.2 (q.firstLevelPerm x)) (hq.2 x)⟩
  inv_mem' := fun {p} hp ↦
    ⟨by simpa using Q.inv_mem hp.1,
     fun x ↦ by simpa using H.inv_mem (hp.2 (p⁻¹.firstLevelPerm x))⟩

/-- Membership criterion for `wreathLiftSubgroup H Q`. -/
@[simp, grind =]
theorem mem_wreathLiftSubgroup_iff {X : Type*} {n : ℕ} (H : Subgroup (TruncatedTreeAut X n))
    (Q : Subgroup (Equiv.Perm X)) (g : TruncatedTreeAut X (n + 1)) :
    g ∈ wreathLiftSubgroup H Q ↔
      g.firstLevelPerm ∈ Q ∧ ∀ x : X, g.restrictLetter x ∈ H := Iff.rfl

/-- Canonical isomorphism `wreathLiftSubgroup H Q ≃* TauCeti.PermSubgroupWreathProduct H X Q`
restricting `TruncatedTreeAut.wreathMulEquiv n`. -/
def wreathLiftSubgroupMulEquiv {X : Type*} {n : ℕ} (H : Subgroup (TruncatedTreeAut X n))
    (Q : Subgroup (Equiv.Perm X)) :
    wreathLiftSubgroup H Q ≃* TauCeti.PermSubgroupWreathProduct H X Q where
  toFun g :=
    ⟨fun y ↦ ⟨g.1.restrictLetter (g.1.firstLevelPerm⁻¹ y), g.2.2 _⟩, ⟨g.1.firstLevelPerm, g.2.1⟩⟩
  invFun w :=
    ⟨wreathMk w.right.1 (fun x ↦ (w.left (w.right.1 x)).1),
      by simp [(w.right).2, fun x ↦ (w.left _).2]⟩
  left_inv g := by
    ext : 1
    simp [wreathMk_firstLevelPerm_restrictLetter]
  right_inv w := by
    apply SemidirectProduct.ext
    · funext y; ext : 1; simp
    · ext : 1; simp
  map_mul' p q := by
    apply SemidirectProduct.ext
    · funext y
      ext : 1
      simp [TauCeti.PermutationWreathProduct.mul_left, firstLevelPerm_mul, mul_inv_rev,
        restrictLetter_mul, Subgroup.smul_def, Equiv.Perm.smul_def]
    · ext : 1
      exact firstLevelPerm_mul p.1 q.1

/-- Cardinality of `wreathLiftSubgroup H Q` over a finite alphabet $X$. -/
theorem card_wreathLiftSubgroup {X : Type*} [Finite X] {n : ℕ}
    (H : Subgroup (TruncatedTreeAut X n)) (Q : Subgroup (Equiv.Perm X)) :
    Nat.card (wreathLiftSubgroup H Q) = Nat.card H ^ Nat.card X * Nat.card Q :=
  (Nat.card_congr (wreathLiftSubgroupMulEquiv H Q).toEquiv).trans
    (TauCeti.PermSubgroupWreathProduct.card Q)

/-- Index of `wreathLiftSubgroup H Q` in $\mathrm{Aut}(X^{[n+1]})$ over a finite alphabet $X$. -/
theorem index_wreathLiftSubgroup {X : Type*} [Finite X] {n : ℕ}
    (H : Subgroup (TruncatedTreeAut X n)) (Q : Subgroup (Equiv.Perm X)) :
    (wreathLiftSubgroup H Q).index = H.index ^ Nat.card X * Q.index := by
  have hposH : 0 < Nat.card H := Nat.card_pos
  have hposQ : 0 < Nat.card Q := Nat.card_pos
  have hpos : 0 < Nat.card H ^ Nat.card X * Nat.card Q := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (wreathLiftSubgroup H Q).index * (Nat.card H ^ Nat.card X * Nat.card Q)
        = (wreathLiftSubgroup H Q).index * Nat.card (wreathLiftSubgroup H Q) := by
            rw [card_wreathLiftSubgroup]
    _ = Nat.card (TruncatedTreeAut X (n + 1)) := Subgroup.index_mul_card _
    _ = Nat.card (TruncatedTreeAut X n) ^ Nat.card X * Nat.card (Equiv.Perm X) := by
          rw [card_succ, Nat.card_perm]
    _ = (H.index * Nat.card H) ^ Nat.card X * (Q.index * Nat.card Q) := by
          rw [Subgroup.index_mul_card H, Subgroup.index_mul_card Q]
    _ = H.index ^ Nat.card X * Q.index * (Nat.card H ^ Nat.card X * Nat.card Q) := by
          rw [mul_pow]; ring

/-- The $n$-fold iterated alternating wreath subgroup
$[A_d]^n \le \mathrm{Aut}((\mathrm{Fin}\,d)^{[n]})$:
$[A_d]^0 = \top$ and $[A_d]^{n+1} = [A_d]^n \wr A_d$. -/
noncomputable def iteratedAltSubgroup (d : ℕ) : (n : ℕ) → Subgroup (TruncatedTreeAut (Fin d) n)
  | 0 => ⊤
  | n + 1 => wreathLiftSubgroup (iteratedAltSubgroup d n) (alternatingGroup (Fin d))

/-- At depth $0$, `iteratedAltSubgroup d 0 = ⊤`. -/
@[simp, grind =]
theorem iteratedAltSubgroup_zero (d : ℕ) : iteratedAltSubgroup d 0 = ⊤ := rfl

/-- Recursive identity `[A_d]^{n+1} = wreathLiftSubgroup [A_d]^n A_d`. -/
theorem iteratedAltSubgroup_succ (d n : ℕ) :
    iteratedAltSubgroup d (n + 1) =
      wreathLiftSubgroup (iteratedAltSubgroup d n) (alternatingGroup (Fin d)) := rfl

/-- Membership in `iteratedAltSubgroup d (n + 1)`. -/
@[simp, grind =]
theorem mem_iteratedAltSubgroup_succ_iff {d n : ℕ} {g : TruncatedTreeAut (Fin d) (n + 1)} :
    g ∈ iteratedAltSubgroup d (n + 1) ↔
      g.firstLevelPerm ∈ alternatingGroup (Fin d) ∧
        ∀ x : Fin d, g.restrictLetter x ∈ iteratedAltSubgroup d n := Iff.rfl

/-- At depth $1$, membership in `iteratedAltSubgroup d 1` is membership of `firstLevelPerm` in
`alternatingGroup (Fin d)`. -/
@[grind =]
theorem mem_iteratedAltSubgroup_one_iff {d : ℕ} {g : TruncatedTreeAut (Fin d) 1} :
    g ∈ iteratedAltSubgroup d 1 ↔ g.firstLevelPerm ∈ alternatingGroup (Fin d) := by
  simp [mem_iteratedAltSubgroup_succ_iff]

/-- The iterated even wreath subgroup $E_{d,n} \le \mathrm{Aut}((\mathrm{Fin}\,d)^{[n]})$:
$E_{d,0} = \top$, $E_{d,1} = \top$, and
$E_{d,n+2} = (E_{d,n+1} \wr \mathrm{Sym}(\mathrm{Fin}\,d)) \cap \ker(\mathrm{sgn}_2)$. -/
noncomputable def iteratedEvenSubgroup (d : ℕ) : (n : ℕ) → Subgroup (TruncatedTreeAut (Fin d) n)
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤ ⊓ (wreathSign d n).ker

/-- At depth $0$, `iteratedEvenSubgroup d 0 = ⊤`. -/
@[simp, grind =]
theorem iteratedEvenSubgroup_zero (d : ℕ) : iteratedEvenSubgroup d 0 = ⊤ := rfl

/-- At depth $1$, `iteratedEvenSubgroup d 1 = ⊤`. -/
@[simp, grind =]
theorem iteratedEvenSubgroup_one (d : ℕ) : iteratedEvenSubgroup d 1 = ⊤ := rfl

/-- Recursive identity for `iteratedEvenSubgroup d (n + 2)`. -/
theorem iteratedEvenSubgroup_succ_succ (d n : ℕ) :
    iteratedEvenSubgroup d (n + 2) =
      wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤ ⊓ (wreathSign d n).ker := rfl

/-- Membership in `iteratedEvenSubgroup d (n + 2)`. -/
@[simp, grind =]
theorem mem_iteratedEvenSubgroup_succ_succ_iff {d n : ℕ}
    {g : TruncatedTreeAut (Fin d) (n + 2)} :
    g ∈ iteratedEvenSubgroup d (n + 2) ↔
      (∀ x : Fin d, g.restrictLetter x ∈ iteratedEvenSubgroup d (n + 1)) ∧
        wreathSign d n g = 1 := by
  simp [iteratedEvenSubgroup_succ_succ, Subgroup.mem_inf, MonoidHom.mem_ker]

/-- At depth $2$, `iteratedEvenSubgroup d 2 = (wreathSignLevelTwo d).ker`. -/
@[simp, grind =]
theorem iteratedEvenSubgroup_two (d : ℕ) :
    iteratedEvenSubgroup d 2 = (wreathSignLevelTwo d).ker := by
  ext g
  simp

/-- Every iterated alternating subgroup is contained in the corresponding iterated even subgroup:
$[A_d]^n \le E_{d,n}$. -/
theorem iteratedAltSubgroup_le_iteratedEvenSubgroup (d : ℕ) :
    ∀ n : ℕ, iteratedAltSubgroup d n ≤ iteratedEvenSubgroup d n
  | 0 => le_top
  | 1 => le_top
  | n + 2 => by
    intro g hg
    rw [mem_iteratedAltSubgroup_succ_iff] at hg
    rw [mem_iteratedEvenSubgroup_succ_succ_iff]
    refine ⟨fun x ↦ iteratedAltSubgroup_le_iteratedEvenSubgroup d (n + 1) (hg.2 x), ?_⟩
    rw [wreathSign_apply, firstLevelSign_apply, Equiv.Perm.mem_alternatingGroup.mp hg.1, one_mul]
    exact Finset.prod_eq_one fun x _ ↦
      Equiv.Perm.mem_alternatingGroup.mp (mem_iteratedAltSubgroup_succ_iff.mp (hg.2 x)).1

/-- Explicit element of $E_{d,n+1}$ (for $d \ge 2$) whose first-level permutation is the swap
$(0\,1)$ and hence has `firstLevelSign = -1`. -/
def oddSwapLift (d : ℕ) (hd : 2 ≤ d) : (n : ℕ) → TruncatedTreeAut (Fin d) (n + 1)
  | 0 => depthOneMulEquiv.symm (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
  | n + 1 => wreathMk (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
      (Function.update 1 ⟨0, by omega⟩ (oddSwapLift d hd n))

/-- `firstLevelPerm` of `oddSwapLift d hd n` is the transposition $(0\,1)$. -/
@[simp, grind =]
theorem firstLevelPerm_oddSwapLift {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, (oddSwapLift d hd n).firstLevelPerm = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  | 0 => firstLevelPerm_depthOneMulEquiv_symm _
  | _ + 1 => firstLevelPerm_wreathMk _ _

/-- `firstLevelSign` of `oddSwapLift d hd n` equals $-1$. -/
@[grind =]
theorem firstLevelSign_oddSwapLift {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    firstLevelSign (oddSwapLift d hd n) = -1 := by
  rw [firstLevelSign_apply, firstLevelPerm_oddSwapLift]
  exact Equiv.Perm.sign_swap (by simp)

/-- `oddSwapLift d hd n` belongs to `iteratedEvenSubgroup d (n + 1)`. -/
theorem oddSwapLift_mem_iteratedEvenSubgroup {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, oddSwapLift d hd n ∈ iteratedEvenSubgroup d (n + 1)
  | 0 => trivial
  | n + 1 => by
    rw [mem_iteratedEvenSubgroup_succ_succ_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [oddSwapLift, restrictLetter_wreathMk]
      by_cases hx : x = ⟨0, by omega⟩
      · subst hx; simpa using oddSwapLift_mem_iteratedEvenSubgroup hd n
      · simp [hx]
    · rw [wreathSign_apply, firstLevelSign_oddSwapLift]
      have hprod : (∏ x : Fin d, firstLevelSign ((oddSwapLift d hd (n + 1)).restrictLetter x)) =
          firstLevelSign (oddSwapLift d hd n) := by
        rw [Finset.prod_eq_single ⟨0, by omega⟩]
        · simp [oddSwapLift]
        · intro x _ hx; simp [oddSwapLift, hx]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hprod, firstLevelSign_oddSwapLift]
      decide

/-- Index recursion for $[A_d]^n$: for $d \ge 2$,
$[\mathrm{Aut}((\mathrm{Fin}\,d)^{[n+1]}) : [A_d]^{n+1}] =
2 \cdot [\mathrm{Aut}((\mathrm{Fin}\,d)^{[n]}) : [A_d]^n]^d$. -/
theorem index_iteratedAltSubgroup_succ {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (iteratedAltSubgroup d (n + 1)).index = 2 * (iteratedAltSubgroup d n).index ^ d := by
  have : Nontrivial (Fin d) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [iteratedAltSubgroup_succ, index_wreathLiftSubgroup, Nat.card_fin,
    alternatingGroup.index_eq_two, mul_comm]

private theorem sum_range_pow_mul_add_one (d n : ℕ) :
    (∑ k ∈ Finset.range n, d ^ k) * d + 1 = ∑ k ∈ Finset.range (n + 1), d ^ k := by
  rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  congr 1

/-- Closed-form index of $[A_d]^n$ in $\mathrm{Aut}((\mathrm{Fin}\,d)^{[n]})$ for $d \ge 2$:
$[\mathrm{Aut}((\mathrm{Fin}\,d)^{[n]}) : [A_d]^n] = 2^{\sum_{k=0}^{n-1} d^k}$. -/
theorem index_iteratedAltSubgroup {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, (iteratedAltSubgroup d n).index = 2 ^ (∑ k ∈ Finset.range n, d ^ k)
  | 0 => by simp
  | n + 1 => by
    rw [index_iteratedAltSubgroup_succ hd n, index_iteratedAltSubgroup hd n, ← pow_mul, ← pow_succ',
      sum_range_pow_mul_add_one]

/-- Recursive cardinality of $[A_d]^{n+1}$:
$|[A_d]^{n+1}| = |[A_d]^n|^d \cdot |A_d|$. -/
theorem card_iteratedAltSubgroup_succ (d n : ℕ) :
    Nat.card (iteratedAltSubgroup d (n + 1)) =
      Nat.card (iteratedAltSubgroup d n) ^ d * Nat.card (alternatingGroup (Fin d)) := by
  rw [iteratedAltSubgroup_succ, card_wreathLiftSubgroup, Nat.card_fin]

/-- Cardinality relation $2^{\sum_{k=0}^{n-1} d^k} \cdot |[A_d]^n| =
|\mathrm{Aut}((\mathrm{Fin}\,d)^{[n]})|$ for $d \ge 2$. -/
theorem card_iteratedAltSubgroup {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    2 ^ (∑ k ∈ Finset.range n, d ^ k) * Nat.card (iteratedAltSubgroup d n) =
      Nat.card (TruncatedTreeAut (Fin d) n) := by
  rw [← index_iteratedAltSubgroup hd n, Subgroup.index_mul_card]

/-- The subgroup $E_{d,n+2}$ has relative index $2$ in the top-wreath subgroup
`wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤` for $d \ge 2$. -/
theorem relIndex_iteratedEvenSubgroup_wreathLift {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (iteratedEvenSubgroup d (n + 2)).relIndex
      (wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤) = 2 := by
  let W := wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤
  let φ : W →* ℤˣ := (wreathSign d n).comp W.subtype
  have hker : φ.ker = (iteratedEvenSubgroup d (n + 2)).subgroupOf W := by
    ext ⟨g, hg⟩
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_subgroupOf, mem_iteratedEvenSubgroup_succ_succ_iff, φ]
    exact ⟨fun h ↦ ⟨hg.2, h⟩, fun h ↦ h.2⟩
  have hsurj : Function.Surjective φ := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨1, map_one _⟩
    · let x₀ : Fin d := ⟨0, by omega⟩
      let x₁ : Fin d := ⟨1, by omega⟩
      refine ⟨⟨wreathMk (Equiv.swap x₀ x₁) 1, by simp [W]⟩, ?_⟩
      have hne : x₀ ≠ x₁ := by simp [x₀, x₁]
      simp [φ, Equiv.Perm.sign_swap hne]
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Subgroup.card_top]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Recursive cardinality identity $2 |E_{d,n+2}| = |E_{d,n+1}|^d \cdot d!$ for $d \ge 2$. -/
theorem two_mul_card_iteratedEvenSubgroup_succ_succ {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    2 * Nat.card (iteratedEvenSubgroup d (n + 2)) =
      Nat.card (iteratedEvenSubgroup d (n + 1)) ^ d * d.factorial := by
  let W := wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤
  have hle : iteratedEvenSubgroup d (n + 2) ≤ W := inf_le_left
  have hmul : (iteratedEvenSubgroup d (n + 2)).relIndex W *
      Nat.card (iteratedEvenSubgroup d (n + 2)) = Nat.card W := by
    have hpos : 0 < W.index := Subgroup.index_pos
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      W.index * ((iteratedEvenSubgroup d (n + 2)).relIndex W *
          Nat.card (iteratedEvenSubgroup d (n + 2)))
          = (iteratedEvenSubgroup d (n + 2)).relIndex W * W.index *
              Nat.card (iteratedEvenSubgroup d (n + 2)) := by ring
      _ = (iteratedEvenSubgroup d (n + 2)).index * Nat.card (iteratedEvenSubgroup d (n + 2)) := by
            rw [Subgroup.relIndex_mul_index hle]
      _ = Nat.card (TruncatedTreeAut (Fin d) (n + 2)) := Subgroup.index_mul_card _
      _ = W.index * Nat.card W := (Subgroup.index_mul_card W).symm
  rw [relIndex_iteratedEvenSubgroup_wreathLift hd n] at hmul
  rw [hmul, card_wreathLiftSubgroup, Nat.card_fin, Subgroup.card_top, Nat.card_perm, Nat.card_fin]

/-- Recursive cardinality formula $|E_{d,n+2}| = |E_{d,n+1}|^d \cdot d! / 2$ for $d \ge 2$. -/
theorem card_iteratedEvenSubgroup_succ_succ {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Nat.card (iteratedEvenSubgroup d (n + 2)) =
      Nat.card (iteratedEvenSubgroup d (n + 1)) ^ d * d.factorial / 2 := by
  rw [← two_mul_card_iteratedEvenSubgroup_succ_succ hd n, Nat.mul_div_right _ (by omega)]

/-- Index recursion for $E_{d,n}$: for $d \ge 2$,
$[\mathrm{Aut}((\mathrm{Fin}\,d)^{[n+2]}) : E_{d,n+2}] =
2 \cdot [\mathrm{Aut}((\mathrm{Fin}\,d)^{[n+1]}) : E_{d,n+1}]^d$. -/
theorem index_iteratedEvenSubgroup_succ_succ {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (iteratedEvenSubgroup d (n + 2)).index = 2 * (iteratedEvenSubgroup d (n + 1)).index ^ d := by
  let W := wreathLiftSubgroup (iteratedEvenSubgroup d (n + 1)) ⊤
  have hle : iteratedEvenSubgroup d (n + 2) ≤ W := inf_le_left
  rw [← Subgroup.relIndex_mul_index hle, relIndex_iteratedEvenSubgroup_wreathLift hd n,
    index_wreathLiftSubgroup, Nat.card_fin, Subgroup.index_top, mul_one]

/-- Closed-form index of $E_{d,n+2}$ in $\mathrm{Aut}((\mathrm{Fin}\,d)^{[n+2]})$ for $d \ge 2$:
$[\mathrm{Aut}((\mathrm{Fin}\,d)^{[n+2]}) : E_{d,n+2}] = 2^{\sum_{k=0}^n d^k}$. -/
theorem index_iteratedEvenSubgroup {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, (iteratedEvenSubgroup d (n + 2)).index = 2 ^ (∑ k ∈ Finset.range (n + 1), d ^ k)
  | 0 => by
    rw [index_iteratedEvenSubgroup_succ_succ hd 0, iteratedEvenSubgroup_one, Subgroup.index_top]
    simp
  | n + 1 => by
    rw [index_iteratedEvenSubgroup_succ_succ hd (n + 1), index_iteratedEvenSubgroup hd n,
      ← pow_mul, ← pow_succ', sum_range_pow_mul_add_one]

/-- Cardinality relation $2^{\sum_{k=0}^n d^k} \cdot |E_{d,n+2}| =
|\mathrm{Aut}((\mathrm{Fin}\,d)^{[n+2]})|$ for $d \ge 2$. -/
theorem card_iteratedEvenSubgroup {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    2 ^ (∑ k ∈ Finset.range (n + 1), d ^ k) * Nat.card (iteratedEvenSubgroup d (n + 2)) =
      Nat.card (TruncatedTreeAut (Fin d) (n + 2)) := by
  rw [← index_iteratedEvenSubgroup hd n, Subgroup.index_mul_card]

/-- Positive and negative witness at $d = 3, n = 2$: `oddSwapLift 3 _ 1` lies in
$E_{3,2} \setminus [A_3]^2$, while swapping $0, 1$ at level $1$ with trivial sections lies outside
$E_{3,2}$. -/
theorem exists_mem_iteratedEvenSubgroup_not_mem_iteratedAltSubgroup_three_two :
    (∃ g : TruncatedTreeAut (Fin 3) 2,
        g ∈ iteratedEvenSubgroup 3 2 ∧ g ∉ iteratedAltSubgroup 3 2) ∧
      (∃ g : TruncatedTreeAut (Fin 3) 2, g ∉ iteratedEvenSubgroup 3 2) := by
  refine ⟨⟨oddSwapLift 3 (by omega) 1, oddSwapLift_mem_iteratedEvenSubgroup (by omega) 1, ?_⟩,
    ⟨wreathMk (Equiv.swap 0 1) 1, ?_⟩⟩
  · intro h
    have hsign := Equiv.Perm.mem_alternatingGroup.mp (mem_iteratedAltSubgroup_succ_iff.mp h).1
    have hneg : firstLevelSign (oddSwapLift 3 (by omega) 1) = -1 :=
      firstLevelSign_oddSwapLift (d := 3) (by omega) 1
    rw [firstLevelSign_apply, hsign] at hneg
    exact absurd hneg (by decide)
  · intro h
    rw [iteratedEvenSubgroup_two, MonoidHom.mem_ker, wreathSignLevelTwo_wreathMk] at h
    have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    simp [hswap] at h

end IteratedWreathSubgroups

/-! ### 3. Transition Compatibility and Kernel of `castSucc` -/

section CastSuccAndKernel

/-- The single-step transition map `castSucc n` maps `iteratedAltSubgroup d (n + 1)` onto
`iteratedAltSubgroup d n`. -/
theorem castSucc_map_iteratedAltSubgroup (d : ℕ) :
    ∀ n : ℕ, (iteratedAltSubgroup d (n + 1)).map (castSucc n) = iteratedAltSubgroup d n
  | 0 => le_antisymm le_top fun h _ ↦ ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
  | n + 1 => by
    ext h
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [mem_iteratedAltSubgroup_succ_iff] at hg ⊢
      refine ⟨hg.1, fun x ↦ ?_⟩
      rw [← castSucc_restrictLetter]
      have hmem : castSucc n (g.restrictLetter x) ∈
          (iteratedAltSubgroup d (n + 1)).map (castSucc n) :=
        ⟨g.restrictLetter x, hg.2 x, rfl⟩
      rwa [castSucc_map_iteratedAltSubgroup d n] at hmem
    · intro hh
      rw [mem_iteratedAltSubgroup_succ_iff] at hh
      have hsec : ∀ x : Fin d, ∃ k ∈ iteratedAltSubgroup d (n + 1),
          castSucc n k = h.restrictLetter x := fun x ↦ by
        have hx : h.restrictLetter x ∈ (iteratedAltSubgroup d (n + 1)).map (castSucc n) := by
          rw [castSucc_map_iteratedAltSubgroup d n]; exact hh.2 x
        exact Subgroup.mem_map.mp hx
      choose f hf_mem hf_cast using hsec
      refine ⟨wreathMk h.firstLevelPerm f, ?_, ?_⟩
      · rw [mem_iteratedAltSubgroup_succ_iff]
        exact ⟨by simpa using hh.1, fun x ↦ by simpa using hf_mem x⟩
      · exact ext_succ (by simp) (fun x ↦ by rw [← castSucc_restrictLetter]; simp [hf_cast x])

/-- The single-step transition map `castSucc n` maps `iteratedEvenSubgroup d (n + 1)` onto
`iteratedEvenSubgroup d n`. -/
theorem castSucc_map_iteratedEvenSubgroup (d : ℕ) :
    ∀ n : ℕ, (iteratedEvenSubgroup d (n + 1)).map (castSucc n) = iteratedEvenSubgroup d n
  | 0 => le_antisymm le_top fun h _ ↦ ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
  | 1 => by
    apply le_antisymm le_top
    intro h _
    simp only [Subgroup.mem_map]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨wreathMk h.firstLevelPerm 1, ?_, ext_succ (by simp) (fun x ↦ Fin.elim0 x)⟩
      rw [iteratedEvenSubgroup_two, MonoidHom.mem_ker, wreathSignLevelTwo_wreathMk]
      have h1 : h.firstLevelPerm = 1 := Subsingleton.elim _ _
      simp [h1]
    · let x₀ : Fin d := ⟨0, hd⟩
      refine ⟨wreathMk h.firstLevelPerm (Function.update 1 x₀ h), ?_,
        ext_succ (by simp) (fun _ ↦ Subsingleton.elim _ _)⟩
      rw [iteratedEvenSubgroup_two, MonoidHom.mem_ker, wreathSignLevelTwo_wreathMk]
      have hprod : (∏ x : Fin d, firstLevelSign (Function.update (1 : Fin d → _) x₀ h x)) =
          firstLevelSign h := by
        rw [Finset.prod_eq_single x₀]
        · simp
        · intro x _ hx; simp [hx]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ x₀))
      rw [hprod, firstLevelSign_apply]
      rcases Int.units_eq_one_or (Equiv.Perm.sign h.firstLevelPerm) with hs | hs <;> simp [hs]
  | n + 2 => by
    ext h
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [mem_iteratedEvenSubgroup_succ_succ_iff] at hg ⊢
      refine ⟨fun x ↦ ?_, by rw [wreathSign_castSucc]; exact hg.2⟩
      rw [← castSucc_restrictLetter]
      have hmem : castSucc (n + 1) (g.restrictLetter x) ∈
          (iteratedEvenSubgroup d (n + 2)).map (castSucc (n + 1)) :=
        ⟨g.restrictLetter x, hg.1 x, rfl⟩
      rwa [castSucc_map_iteratedEvenSubgroup d (n + 1)] at hmem
    · intro hh
      rw [mem_iteratedEvenSubgroup_succ_succ_iff] at hh
      have hsec : ∀ x : Fin d, ∃ k ∈ iteratedEvenSubgroup d (n + 2),
          castSucc (n + 1) k = h.restrictLetter x := fun x ↦ by
        have hx : h.restrictLetter x ∈
            (iteratedEvenSubgroup d (n + 2)).map (castSucc (n + 1)) := by
          rw [castSucc_map_iteratedEvenSubgroup d (n + 1)]; exact hh.1 x
        exact Subgroup.mem_map.mp hx
      choose f hf_mem hf_cast using hsec
      let g : TruncatedTreeAut (Fin d) (n + 3) := wreathMk h.firstLevelPerm f
      have hg_cast : castSucc (n + 2) g = h :=
        ext_succ (by simp [g]) (fun x ↦ by rw [← castSucc_restrictLetter]; simp [g, hf_cast x])
      refine ⟨g, ?_, hg_cast⟩
      rw [mem_iteratedEvenSubgroup_succ_succ_iff]
      refine ⟨fun x ↦ by simpa [g] using hf_mem x, ?_⟩
      rw [← wreathSign_castSucc, hg_cast, hh.2]

/-- Bottom-fiber permutation on $X$ induced by $g \in \mathrm{Aut}(X^{[n+1]})$ at a level-$n$
vertex $v \in X^n$. -/
def fiberPerm {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 1)) (v : List.Vector X n) :
    Equiv.Perm X :=
  ((extendHom (n + 1) g).restrict v.toList).firstLevelPerm

/-- Definitional unfolding of `fiberPerm g v`. -/
theorem fiberPerm_def {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 1)) (v : List.Vector X n) :
    fiberPerm g v = ((extendHom (n + 1) g).restrict v.toList).firstLevelPerm := rfl

/-- At depth $n = 0$, `fiberPerm g .nil = g.firstLevelPerm`. -/
@[simp, grind =]
theorem fiberPerm_nil {X : Type*} (g : TruncatedTreeAut X 1) :
    fiberPerm g .nil = g.firstLevelPerm := by
  have h1 : (extendHom 1 g).firstLevelPerm = g.firstLevelPerm := by
    rw [← firstLevelPerm_truncHom 0 (extendHom 1 g), TreeAut.truncHom_extendHom]
  simpa [fiberPerm_def] using h1

/-- `fiberPerm` of `1` is `1`. -/
@[simp, grind =]
theorem fiberPerm_one {X : Type*} {n : ℕ} (v : List.Vector X n) :
    fiberPerm (1 : TruncatedTreeAut X (n + 1)) v = 1 := by
  simp [fiberPerm_def]

/-- Recursive reduction of `fiberPerm` along `x ::ᵥ w`. -/
@[simp, grind =]
theorem fiberPerm_cons {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 2))
    (x : X) (w : List.Vector X n) :
    fiberPerm g (x ::ᵥ w) = fiberPerm (g.restrictLetter x) w := by
  have h1 : (extendHom (n + 2) g).restrict (x ::ᵥ w).toList =
      ((extendHom (n + 2) g).restrictLetter x).restrict w.toList := by
    change (extendHom (n + 2) g).restrict ([x] ++ w.toList) = _
    rw [TreeAut.restrict_append, TreeAut.restrictLetter_def]
  have h2 : TreeAut.truncHom (n + 1) ((extendHom (n + 2) g).restrictLetter x) =
      g.restrictLetter x := by
    rw [← truncHom_restrictLetter, TreeAut.truncHom_extendHom]
  have h3 : TreeAut.truncHom 1 (((extendHom (n + 2) g).restrictLetter x).restrict w.toList) =
      TreeAut.truncHom 1 ((extendHom (n + 1) (g.restrictLetter x)).restrict w.toList) := by
    have ha := truncHom_restrict (d := n + 1) ((extendHom (n + 2) g).restrictLetter x) w
    have hb := truncHom_restrict (d := n + 1) (extendHom (n + 1) (g.restrictLetter x)) w
    rw [h2] at ha
    rw [TreeAut.truncHom_extendHom] at hb
    simpa [castLE_truncHom] using congrArg (castLE (by omega : 1 ≤ n + 1 - n)) (ha.symm.trans hb)
  rw [fiberPerm_def, h1, ← firstLevelPerm_truncHom 0, h3, firstLevelPerm_truncHom, fiberPerm_def]

/-- Cocycle law for `fiberPerm`: `fiberPerm (p * q) v = fiberPerm p (q • v) * fiberPerm q v`. -/
@[simp, grind =]
theorem fiberPerm_mul {X : Type*} {n : ℕ} (p q : TruncatedTreeAut X (n + 1))
    (v : List.Vector X n) :
    fiberPerm (p * q) v = fiberPerm p (q • v) * fiberPerm q v := by
  simp [fiberPerm_def]

/-- Constructing an element of `ker (castSucc n)` from a family of bottom-fiber permutations
$\varphi : X^n \to \mathrm{Sym}(X)$. -/
def ofFiberPerm {X : Type*} :
    {n : ℕ} → (List.Vector X n → Equiv.Perm X) → TruncatedTreeAut X (n + 1)
  | 0, φ => depthOneMulEquiv.symm (φ .nil)
  | _ + 1, φ => wreathMk 1 (fun x ↦ ofFiberPerm (fun w ↦ φ (x ::ᵥ w)))

/-- `castSucc n (ofFiberPerm φ) = 1`. -/
@[simp, grind =]
theorem castSucc_ofFiberPerm {X : Type*} :
    ∀ {n : ℕ} (φ : List.Vector X n → Equiv.Perm X), castSucc n (ofFiberPerm φ) = 1
  | 0, _ => Subsingleton.elim _ _
  | n + 1, φ => ext_succ (by simp [ofFiberPerm]) (fun x ↦ by
      rw [← castSucc_restrictLetter]
      simp [ofFiberPerm, castSucc_ofFiberPerm])

/-- `fiberPerm (ofFiberPerm φ) v = φ v`. -/
@[simp, grind =]
theorem fiberPerm_ofFiberPerm {X : Type*} :
    ∀ {n : ℕ} (φ : List.Vector X n → Equiv.Perm X) (v : List.Vector X n),
      fiberPerm (ofFiberPerm φ) v = φ v
  | 0, φ, v => by
    rw [Subsingleton.elim v .nil, fiberPerm_nil]
    exact firstLevelPerm_depthOneMulEquiv_symm (φ .nil)
  | n + 1, φ, v => by
    obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons v
    rw [fiberPerm_cons]
    simpa [ofFiberPerm] using fiberPerm_ofFiberPerm (fun u ↦ φ (x ::ᵥ u)) w

/-- Any `g ∈ (castSucc n).ker` is reconstructed by `ofFiberPerm (fiberPerm g)`. -/
theorem ofFiberPerm_fiberPerm_of_castSucc_eq_one {X : Type*} :
    ∀ {n : ℕ} {g : TruncatedTreeAut X (n + 1)},
      castSucc n g = 1 → ofFiberPerm (fiberPerm g) = g
  | 0, g, _ => ext_succ (by simp [ofFiberPerm]) (fun _ ↦ Subsingleton.elim _ _)
  | n + 1, g, hg => by
    apply ext_succ
    · have h1 : g.firstLevelPerm = 1 := by
        rw [← firstLevelPerm_castSucc, hg, firstLevelPerm_one]
      simp [ofFiberPerm, h1]
    · intro x
      have hx : castSucc n (g.restrictLetter x) = 1 := by
        rw [castSucc_restrictLetter, hg, one_restrictLetter]
      simpa [ofFiberPerm] using ofFiberPerm_fiberPerm_of_castSucc_eq_one hx

/-- Canonical group isomorphism $\ker(\mathrm{castSucc}_n) \simeq^* (X^n \to \mathrm{Sym}(X))$
sending $g$ to its family of bottom-fiber permutations `fiberPerm g`. -/
def kerCastSuccMulEquiv (X : Type*) (n : ℕ) :
    (castSucc (X := X) n).ker ≃* (List.Vector X n → Equiv.Perm X) where
  toFun g := fiberPerm g.1
  invFun φ := ⟨ofFiberPerm φ, castSucc_ofFiberPerm φ⟩
  left_inv g := Subtype.ext (ofFiberPerm_fiberPerm_of_castSucc_eq_one g.2)
  right_inv φ := funext (fiberPerm_ofFiberPerm φ)
  map_mul' p q := by
    funext v
    have hqv : q.1 • v = v := by
      rw [smul_eq_levelPerm (Nat.le_succ n)]
      have hq : q.1.levelPerm (Nat.le_succ n) = (castSucc n q.1).levelPerm le_rfl := rfl
      rw [hq, q.2]; rfl
    change fiberPerm (p.1 * q.1) v = fiberPerm p.1 v * fiberPerm q.1 v
    rw [fiberPerm_mul, hqv]

/-- Forward evaluation of `kerCastSuccMulEquiv`. -/
@[simp, grind =]
theorem kerCastSuccMulEquiv_apply {X : Type*} {n : ℕ}
    (g : (castSucc (X := X) n).ker) (v : List.Vector X n) :
    kerCastSuccMulEquiv X n g v = fiberPerm g.1 v := rfl

/-- Snoc vector appending a single letter `x` at the end of a length-`n` vector `v`. -/
def vectorSnoc {X : Type*} {n : ℕ} (v : List.Vector X n) (x : X) : List.Vector X (n + 1) :=
  ⟨v.toList ++ [x], by rw [List.length_append, v.toList_length, List.length_singleton]⟩

/-- `vectorSnoc` commutes with `cons`. -/
@[simp, grind =]
theorem vectorSnoc_cons {X : Type*} {n : ℕ} (a : X) (v : List.Vector X n) (x : X) :
    vectorSnoc (a ::ᵥ v) x = a ::ᵥ vectorSnoc v x :=
  List.Vector.eq _ _ rfl

/-- Characterization of $[A_d]^{n+1} \cap \ker(\mathrm{castSucc}_n)$ via `fiberPerm`. -/
theorem mem_iteratedAltSubgroup_of_castSucc_eq_one_iff {d : ℕ} :
    ∀ {n : ℕ} {g : TruncatedTreeAut (Fin d) (n + 1)}, castSucc n g = 1 →
      (g ∈ iteratedAltSubgroup d (n + 1) ↔
        ∀ v : List.Vector (Fin d) n, fiberPerm g v ∈ alternatingGroup (Fin d))
  | 0, g, _ => by
    rw [mem_iteratedAltSubgroup_one_iff]
    exact ⟨fun h v ↦ by rw [Subsingleton.elim v .nil, fiberPerm_nil]; exact h,
      fun h ↦ by simpa using h .nil⟩
  | n + 1, g, hg => by
    have h1 : g.firstLevelPerm = 1 := by
      rw [← firstLevelPerm_castSucc, hg, firstLevelPerm_one]
    rw [mem_iteratedAltSubgroup_succ_iff, h1]
    simp only [Subgroup.one_mem, true_and]
    constructor
    · intro h v
      obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons v
      rw [fiberPerm_cons]
      have hx : castSucc n (g.restrictLetter x) = 1 := by
        rw [castSucc_restrictLetter, hg, one_restrictLetter]
      exact (mem_iteratedAltSubgroup_of_castSucc_eq_one_iff hx).mp (h x) w
    · intro h x
      have hx : castSucc n (g.restrictLetter x) = 1 := by
        rw [castSucc_restrictLetter, hg, one_restrictLetter]
      rw [mem_iteratedAltSubgroup_of_castSucc_eq_one_iff hx]
      intro w
      simpa [fiberPerm_cons] using h (x ::ᵥ w)

/-- Characterization of $E_{d,n+2} \cap \ker(\mathrm{castSucc}_{n+1})$ via `fiberPerm`. -/
theorem mem_iteratedEvenSubgroup_of_castSucc_eq_one_iff {d : ℕ} :
    ∀ {n : ℕ} {g : TruncatedTreeAut (Fin d) (n + 2)}, castSucc (n + 1) g = 1 →
      (g ∈ iteratedEvenSubgroup d (n + 2) ↔
        ∀ v : List.Vector (Fin d) n,
          (∏ x : Fin d, Equiv.Perm.sign (fiberPerm g (vectorSnoc v x))) = 1)
  | 0, g, hg => by
    have h1 : g.firstLevelPerm = 1 := by
      rw [← firstLevelPerm_castSucc, hg, firstLevelPerm_one]
    rw [iteratedEvenSubgroup_two, MonoidHom.mem_ker, wreathSignLevelTwo_apply,
      firstLevelSign_apply, h1, map_one, one_mul]
    have hprod : (∏ x : Fin d, firstLevelSign (g.restrictLetter x)) =
        ∏ x : Fin d, Equiv.Perm.sign (fiberPerm g (vectorSnoc .nil x)) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hv : vectorSnoc (.nil : List.Vector (Fin d) 0) x = x ::ᵥ .nil := List.Vector.eq _ _ rfl
      rw [hv, fiberPerm_cons, fiberPerm_nil, firstLevelSign_apply]
    rw [hprod]
    exact ⟨fun h v ↦ by rw [Subsingleton.elim v .nil]; exact h, fun h ↦ h .nil⟩
  | n + 1, g, hg => by
    rw [mem_iteratedEvenSubgroup_succ_succ_iff]
    have hsgn : wreathSign d (n + 1) g = 1 := by rw [← wreathSign_castSucc, hg, map_one]
    simp only [hsgn, and_true]
    constructor
    · intro h v
      obtain ⟨a, w, rfl⟩ := List.Vector.exists_eq_cons v
      have ha : castSucc (n + 1) (g.restrictLetter a) = 1 := by
        rw [castSucc_restrictLetter, hg, one_restrictLetter]
      simpa [vectorSnoc_cons, fiberPerm_cons] using
        (mem_iteratedEvenSubgroup_of_castSucc_eq_one_iff ha).mp (h a) w
    · intro h a
      have ha : castSucc (n + 1) (g.restrictLetter a) = 1 := by
        rw [castSucc_restrictLetter, hg, one_restrictLetter]
      rw [mem_iteratedEvenSubgroup_of_castSucc_eq_one_iff ha]
      intro w
      simpa [vectorSnoc_cons, fiberPerm_cons] using h (a ::ᵥ w)

end CastSuccAndKernel

/-! ### 4. $\mathbb{F}_2$ Block-Hyperplane Generation -/

section BlockHyperplaneGeneration

/-- Intersection of all block zero-sum hyperplanes in $\mathbb{F}_2^{\iota \times \beta}$:
$\mathcal{H} = \{v : \iota \times \beta \to \mathbb{Z}/2\mathbb{Z} \mid \forall i \in \iota,\;
\sum_{b \in \beta} v(i, b) = 0\}$. -/
def blockZeroSumSubmodule (ι β : Type*) [Fintype β] :
    Submodule (ZMod 2) (ι × β → ZMod 2) where
  carrier := {v | ∀ i : ι, (∑ b : β, v (i, b)) = 0}
  add_mem' {u v} hu hv i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu i, hv i, add_zero]
  zero_mem' _ := by simp
  smul_mem' c {v} hv i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv i, mul_zero]

/-- Membership criterion for `blockZeroSumSubmodule ι β`. -/
@[simp, grind =]
theorem mem_blockZeroSumSubmodule_iff {ι β : Type*} [Fintype β] {v : ι × β → ZMod 2} :
    v ∈ blockZeroSumSubmodule ι β ↔ ∀ i : ι, (∑ b : β, v (i, b)) = 0 := Iff.rfl

/-- A subset $S \subseteq \iota \times \beta$ satisfies `IsBlockSelection r e S` if there exists a
set $B \subseteq \iota$ of $r$ active blocks such that $S$ meets every block $i \in B$ in exactly
$e$ elements and is empty on every block $i \notin B$. -/
def IsBlockSelection {ι β : Type*} [Fintype β] [DecidableEq ι] [DecidableEq β]
    (r e : ℕ) (S : Finset (ι × β)) : Prop :=
  ∃ B : Finset ι, B.card = r ∧
    (∀ i ∈ B, (Finset.univ.filter (fun b : β ↦ (i, b) ∈ S)).card = e) ∧
    (∀ i ∉ B, ∀ b : β, (i, b) ∉ S)

/-- Definitional unfolding of `IsBlockSelection`. -/
theorem isBlockSelection_def {ι β : Type*} [Fintype β] [DecidableEq ι] [DecidableEq β]
    (r e : ℕ) (S : Finset (ι × β)) :
    IsBlockSelection r e S =
      ∃ B : Finset ι, B.card = r ∧
        (∀ i ∈ B, (Finset.univ.filter (fun b : β ↦ (i, b) ∈ S)).card = e) ∧
        (∀ i ∉ B, ∀ b : β, (i, b) ∉ S) := rfl

/-- $\mathbb{F}_2$-valued indicator vector of a finite set $S \subseteq \iota \times \beta$. -/
def blockIndicator {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset (ι × β)) : ι × β → ZMod 2 :=
  fun p ↦ if p ∈ S then 1 else 0

/-- Evaluation of `blockIndicator S`. -/
@[simp, grind =]
theorem blockIndicator_apply {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset (ι × β)) (p : ι × β) :
    blockIndicator S p = if p ∈ S then 1 else 0 := rfl

/-- If $e$ is even and $S$ satisfies `IsBlockSelection r e S`, then `blockIndicator S` lies in
`blockZeroSumSubmodule ι β`. -/
theorem blockIndicator_mem_blockZeroSumSubmodule {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    [Fintype β] {r e : ℕ} (he : Even e) {S : Finset (ι × β)} (hS : IsBlockSelection r e S) :
    blockIndicator S ∈ blockZeroSumSubmodule ι β := by
  rcases hS with ⟨B, _, hB, hout⟩
  intro i
  by_cases hi : i ∈ B
  · have hsum : (∑ b : β, blockIndicator S (i, b)) =
        ((Finset.univ.filter (fun b : β ↦ (i, b) ∈ S)).card : ZMod 2) := by
      simp [blockIndicator_apply, Finset.sum_boole]
    rw [hsum, hB i hi]
    rcases he with ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hkk : (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) := by ring
    rw [hkk, h2, zero_mul]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [blockIndicator_apply, hout i hi b]

/-- Block-hyperplane generation over $\mathbb{F}_2$: for $1 \le r \le |\iota|$ and even $e$ with
$2 \le e < |\beta|$, the indicator vectors of all $(r, e)$-block selections span
`blockZeroSumSubmodule ι β`. -/
theorem span_blockSelection_eq_blockZeroSumSubmodule {ι β : Type*}
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    {r e : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card ι)
    (he_even : Even e) (he2 : 2 ≤ e) (he_lt : e < Fintype.card β) :
    Submodule.span (ZMod 2)
        {v : ι × β → ZMod 2 | ∃ S : Finset (ι × β), IsBlockSelection r e S ∧ v = blockIndicator S} =
      blockZeroSumSubmodule ι β := by
  let gen : Set (ι × β → ZMod 2) :=
    {v | ∃ S : Finset (ι × β), IsBlockSelection r e S ∧ v = blockIndicator S}
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨S, hS, rfl⟩
    exact blockIndicator_mem_blockZeroSumSubmodule he_even hS
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hpair : ∀ (i : ι) (b₁ b₂ : β),
        (fun p : ι × β ↦ (if p = (i, b₁) then (1 : ZMod 2) else 0) +
          (if p = (i, b₂) then (1 : ZMod 2) else 0)) ∈ Submodule.span (ZMod 2) gen := by
      intro i b₁ b₂
      by_cases hbb : b₁ = b₂
      · subst hbb
        have hzero : (fun p : ι × β ↦ (if p = (i, b₁) then (1 : ZMod 2) else 0) +
            (if p = (i, b₁) then (1 : ZMod 2) else 0)) = 0 := by
          funext p; by_cases hp : p = (i, b₁) <;> simp [hp, h11]
        rw [hzero]; exact Submodule.zero_mem _
      · have hcard_erase : r - 1 ≤ (Finset.univ.erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
        obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq hcard_erase
        have hiB' : i ∉ B' := fun h ↦ (Finset.mem_erase.mp (hB'_sub h)).1 rfl
        let B : Finset ι := insert i B'
        have hB_card : B.card = r := by rw [Finset.card_insert_of_notMem hiB', hB'_card]; omega
        have hrest_card : e - 1 ≤ ((Finset.univ.erase b₁).erase b₂).card := by
          have hb₂ : b₂ ∈ Finset.univ.erase b₁ :=
            Finset.mem_erase.mpr ⟨Ne.symm hbb, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hb₂, Finset.card_erase_of_mem (Finset.mem_univ b₁),
            Finset.card_univ]
          omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrest_card
        have hb₁T : b₁ ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT_sub h)).2).1 rfl
        have hb₂T : b₂ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl
        obtain ⟨C, _, hC_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset β))
          (by rw [Finset.card_univ]; omega : e ≤ (Finset.univ : Finset β).card)
        let S₁ : Finset (ι × β) := ({i} ×ˢ insert b₁ T) ∪ (B' ×ˢ C)
        let S₂ : Finset (ι × β) := ({i} ×ˢ insert b₂ T) ∪ (B' ×ˢ C)
        have hsel : ∀ (A : Finset β), A.card = e →
            IsBlockSelection r e (({i} ×ˢ A) ∪ (B' ×ˢ C)) := by
          intro A hA
          refine ⟨B, hB_card, fun j hj ↦ ?_, fun j hj b hmem ↦ ?_⟩
          · by_cases hji : j = i
            · subst hji
              have hfilt : Finset.univ.filter
                  (fun b : β ↦ (j, b) ∈ ({j} ×ˢ A) ∪ (B' ×ˢ C)) = A := by ext b; simp [hiB']
              rw [hfilt, hA]
            · have hjB' : j ∈ B' := (Finset.mem_insert.mp hj).resolve_left hji
              have hfilt : Finset.univ.filter
                  (fun b : β ↦ (j, b) ∈ ({i} ×ˢ A) ∪ (B' ×ˢ C)) = C := by
                ext b; simp [Ne.symm hji, hjB']
              rw [hfilt, hC_card]
          · simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hmem
            rcases hmem with ⟨rfl, _⟩ | ⟨hjB', _⟩
            · exact hj (Finset.mem_insert_self _ _)
            · exact hj (Finset.mem_insert_of_mem hjB')
        have hS₁ : IsBlockSelection r e S₁ :=
          hsel _ (by rw [Finset.card_insert_of_notMem hb₁T, hT_card]; omega)
        have hS₂ : IsBlockSelection r e S₂ :=
          hsel _ (by rw [Finset.card_insert_of_notMem hb₂T, hT_card]; omega)
        have hsum_eq : blockIndicator S₁ + blockIndicator S₂ =
            fun p : ι × β ↦ (if p = (i, b₁) then (1 : ZMod 2) else 0) +
              (if p = (i, b₂) then (1 : ZMod 2) else 0) := by
          funext ⟨j, b⟩
          simp only [Pi.add_apply, blockIndicator_apply, S₁, S₂,
            Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
            Prod.mk.injEq]
          by_cases hji : j = i
          · subst hji
            by_cases hb1 : b = b₁
            · subst hb1; simp [hbb, hb₁T, hiB']
            · by_cases hb2 : b = b₂
              · subst hb2; simp [Ne.symm hbb, hb₂T, hiB']
              · by_cases hbT : b ∈ T <;> simp [hb1, hb2, hbT, hiB', h11]
          · by_cases hmem : j ∈ B' ∧ b ∈ C <;> simp [hji, hmem, h11]
        rw [← hsum_eq]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨S₁, hS₁, rfl⟩)
          (Submodule.subset_span ⟨S₂, hS₂, rfl⟩)
    intro v hv
    obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
    let slice : ι → (ι × β → ZMod 2) := fun i ↦
      ∑ b ∈ Finset.univ.erase b₀,
        v (i, b) • (fun p : ι × β ↦ (if p = (i, b) then (1 : ZMod 2) else 0) +
          (if p = (i, b₀) then (1 : ZMod 2) else 0))
    have hv_eq : v = ∑ i : ι, slice i := by
      funext ⟨j, c⟩
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [slice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hc : c = b₀
        · subst hc
          have hsum_er : (∑ b ∈ Finset.univ.erase c,
              v (j, b) * ((if (j, c) = (j, b) then (1 : ZMod 2) else 0) +
                (if (j, c) = (j, c) then (1 : ZMod 2) else 0))) =
              ∑ b ∈ Finset.univ.erase c, v (j, b) := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            simp [Ne.symm (Finset.mem_erase.mp hb).1]
          rw [hsum_er]
          have hzero : v (j, c) + ∑ b ∈ Finset.univ.erase c, v (j, b) = 0 := by
            simpa [Finset.add_sum_erase _ _ (Finset.mem_univ c)] using hv j
          have hneg : ∀ a : ZMod 2, -a = a := by decide
          exact (eq_neg_of_add_eq_zero_left hzero).trans (hneg _)
        · rw [Finset.sum_eq_single c]
          · simp [hc]
          · intro b _ hbc; simp [Ne.symm hbc, hc]
          · intro hc_not; exact False.elim (hc_not (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩))
      · intro i _ hij
        simp only [slice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hij]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    rw [hv_eq]
    refine sum_mem fun i _ ↦ sum_mem fun b _ ↦ Submodule.smul_mem _ _ (hpair i b b₀)

/-- Cardinality of the block zero-sum submodule over $\mathbb{F}_2$: for nonempty finite $\beta$,
$|\mathcal{H}| = 2^{|\iota| \cdot (|\beta| - 1)}$. -/
theorem card_blockZeroSumSubmodule (ι β : Type*) [Fintype ι] [Fintype β] [Nonempty β] :
    Nat.card (blockZeroSumSubmodule ι β) = 2 ^ (Fintype.card ι * (Fintype.card β - 1)) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty β›
  let e : blockZeroSumSubmodule ι β ≃ (ι × {b : β // b ≠ b₀} → ZMod 2) :=
    { toFun := fun v p ↦ v.1 (p.1, p.2.1)
      invFun := fun f ↦
        ⟨fun p ↦ if h : p.2 = b₀ then ∑ b : {b : β // b ≠ b₀}, f (p.1, b) else f (p.1, ⟨p.2, h⟩),
          by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
            have hsum_er : (∑ b ∈ Finset.univ.erase b₀,
                if h : b = b₀ then ∑ x : {x : β // x ≠ b₀}, f (i, x) else f (i, ⟨b, h⟩)) =
                ∑ b : {b : β // b ≠ b₀}, f (i, b) :=
              Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_erase.mp hb).1⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun ⟨b, hb⟩ _ ↦ ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩)
                (fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1])
            simp only [↓reduceDIte, hsum_er]
            have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
            exact hadd _⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        funext ⟨i, b⟩
        by_cases hb : b = b₀
        · subst hb
          simp only [↓reduceDIte]
          have hsum_er : (∑ x : {x : β // x ≠ b}, v (i, x.1)) =
              ∑ x ∈ Finset.univ.erase b, v (i, x) :=
            Finset.sum_bij (fun (x : {x : β // x ≠ b}) _ ↦ x.1)
              (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum_er]
          have hzero : v (i, b) + ∑ x ∈ Finset.univ.erase b, v (i, x) = 0 := by
            simpa [Finset.add_sum_erase _ _ (Finset.mem_univ b)] using hv i
          have hneg : ∀ a : ZMod 2, -a = a := by decide
          exact (eq_neg_of_add_eq_zero_right hzero).trans (hneg _)
        · simp [hb]
      right_inv := fun f ↦ by
        funext ⟨i, ⟨b, hb⟩⟩
        simp [hb] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

end BlockHyperplaneGeneration

end TruncatedTreeAut
