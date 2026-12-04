module

public import PaperLib.RepresentationTheory.Crystal.Demazure
public import TauCeti.RepresentationTheory.Crystal.Component
public import TauCeti.RepresentationTheory.Crystal.Tensor

import TauCeti.RepresentationTheory.Crystal.Highest

/-!
# Crystal String Tails, Raising Closures, Levi Branching, and Tensor Demazure Properties

For normal crystals over `P : RootDatum ι X Y` with base `b : P.Base`, this module develops
`i`-string tails (`stringTail`) and string reversal, raising saturations (`stringRaiseSaturate`,
`raiseClosure`), rigidity of strict morphisms and isomorphisms from a unique highest element, and
Levi crystal graphs (`leviGraph`) with tensor-product Demazure string and word-saturation lemmas on
`c.tensor d`, together with sharpness benchmarks on `typeA1SymSqCrystal`.

## Main declarations

* `stringTail`, `stringReflection_stringHead`, `stringReflection_stringTail`: string tails.
* `stringRaiseSaturate`, `raiseClosure`, `stringRaiseSaturate_subset_iff`,
  `raiseClosure_eq_self_iff`: raising saturation and raising word closure.
* `StrictHom.eq_of_unique_highest`, `StrictIso.eq_of_unique_highest`: highest-element rigidity.
* `leviGraph`, `HasDemazureStringProp.inter_leviComponent_supp`: Levi branching.
* `hasDemazureStringProp_singleton_prod`, `f_closed_of_hasDemazureStringProp_prod`,
  `stringSaturate_prod_of_e_closed_of_ef_closed`, `wordSaturate_prod_of_forall_ef_closed`:
  tensor-product Demazure lemmas.
-/

public section

namespace TauCeti.NormalCrystal

section TailAndRaise

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-! ### `i`-string tails and interaction with string heads and string reflections -/

/-- The lowest element $\mathrm{bot}_i(x) = \tilde{f}_i^{\varphi_i(x)}(x)$ of the `i`-string
through `x` in a normal crystal. -/
noncomputable def stringTail (i : b.support) (x : B) : B :=
  (c.fIter i (c.φ i x) x).get (c.isSome_fIter_iff.mpr le_rfl)

theorem stringTail_def (i : b.support) (x : B) :
    c.stringTail i x = (c.fIter i (c.φ i x) x).get (c.isSome_fIter_iff.mpr le_rfl) := (rfl)

/-- Lowering `x` by `c.φ i x` steps along `i` reaches `c.stringTail i x`. -/
theorem fIter_φ_eq_some_stringTail (i : b.support) (x : B) :
    c.fIter i (c.φ i x) x = some (c.stringTail i x) := (Option.some_get _).symm

/-- Raising `c.stringTail i x` by `c.φ i x` steps along `i` recovers `x`. -/
theorem eIter_φ_stringTail (i : b.support) (x : B) :
    c.eIter i (c.φ i x) (c.stringTail i x) = some x :=
  c.fIter_eq_some_iff.mp (c.fIter_φ_eq_some_stringTail i x)

@[simp, grind =] theorem φ_stringTail (i : b.support) (x : B) : c.φ i (c.stringTail i x) = 0 := by
  have h := c.φ_of_fIter_eq_some (c.fIter_φ_eq_some_stringTail i x); omega

@[simp, grind =] theorem f_stringTail (i : b.support) (x : B) : c.f i (c.stringTail i x) = none :=
  c.φ_eq_zero_iff.mp (c.φ_stringTail i x)

/-- The weight of `c.stringTail i x` equals `c.wt x - c.φ i x • P.root i`. -/
theorem wt_stringTail (i : b.support) (x : B) :
    c.wt (c.stringTail i x) = c.wt x - c.φ i x • P.root i :=
  c.wt_of_fIter_eq_some (c.fIter_φ_eq_some_stringTail i x)

/-- The raising string length at `c.stringTail i x` is `ε i x + φ i x`. -/
theorem ε_stringTail (i : b.support) (x : B) : c.ε i (c.stringTail i x) = c.ε i x + c.φ i x :=
  c.ε_of_fIter_eq_some (c.fIter_φ_eq_some_stringTail i x)

@[simp, grind =] theorem stringTail_stringTail (i : b.support) (x : B) :
    c.stringTail i (c.stringTail i x) = c.stringTail i x := by
  have h := c.fIter_φ_eq_some_stringTail i (c.stringTail i x)
  rw [c.φ_stringTail i x, fIter_zero, Option.some.injEq] at h; exact h.symm

theorem stringTail_eq_self_iff (i : b.support) {x : B} : c.stringTail i x = x ↔ c.f i x = none := by
  refine ⟨fun h ↦ h ▸ c.f_stringTail i x, fun h ↦ ?_⟩
  have hf := c.fIter_φ_eq_some_stringTail i x
  rw [c.φ_eq_zero_iff.mpr h, fIter_zero, Option.some.injEq] at hf; exact hf.symm

/-- An `i`-lowest element (`c.f i x = none`) equals its own `i`-string tail. -/
theorem stringTail_eq_of_f_eq_none (i : b.support) {x : B} (h : c.f i x = none) :
    c.stringTail i x = x := (c.stringTail_eq_self_iff i).mpr h

/-- Lowering along `f i` preserves the `i`-string tail. -/
theorem stringTail_of_f_eq_some (i : b.support) {x y : B} (h : c.f i x = some y) :
    c.stringTail i y = c.stringTail i x := by
  have hx := c.fIter_φ_eq_some_stringTail i x
  rw [(c.φ_of_f_eq_some h).symm, fIter_succ, h, Option.bind_some,
    c.fIter_φ_eq_some_stringTail i y] at hx
  exact Option.some.inj hx

/-- Raising along `e i` preserves the `i`-string tail. -/
theorem stringTail_of_e_eq_some (i : b.support) {x y : B} (h : c.e i x = some y) :
    c.stringTail i y = c.stringTail i x := (c.stringTail_of_f_eq_some i (c.e_eq_some_iff.mp h)).symm

/-- Iterated lowering along `fIter i` preserves the `i`-string tail. -/
theorem stringTail_of_fIter_eq_some (i : b.support) {n : ℕ} {x y : B}
    (h : c.fIter i n x = some y) : c.stringTail i y = c.stringTail i x := by
  induction n generalizing x with
  | zero => rw [fIter_zero, Option.some.injEq] at h; exact h ▸ rfl
  | succ _ ih =>
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp (c.fIter_succ _ x ▸ h)
    rw [ih hy, c.stringTail_of_f_eq_some i hz]

/-- Iterated raising along `eIter i` preserves the `i`-string tail. -/
theorem stringTail_of_eIter_eq_some (i : b.support) {n : ℕ} {x y : B}
    (h : c.eIter i n x = some y) : c.stringTail i y = c.stringTail i x :=
  (c.stringTail_of_fIter_eq_some i (c.fIter_eq_some_iff.mpr h)).symm

/-- The `i`-string head of `c.stringTail i x` agrees with `c.stringHead i x`. -/
@[simp, grind =] theorem stringHead_stringTail (i : b.support) (x : B) :
    c.stringHead i (c.stringTail i x) = c.stringHead i x :=
  c.stringHead_of_fIter_eq_some i (c.fIter_φ_eq_some_stringTail i x)

/-- The `i`-string tail of `c.stringHead i x` agrees with `c.stringTail i x`. -/
@[simp, grind =] theorem stringTail_stringHead (i : b.support) (x : B) :
    c.stringTail i (c.stringHead i x) = c.stringTail i x :=
  c.stringTail_of_eIter_eq_some i (c.eIter_ε_eq_some_stringHead i x)

/-- Kashiwara's `i`-string reflection sends `c.stringHead i x` to `c.stringTail i x`. -/
theorem stringReflection_stringHead (i : b.support) (x : B) :
    c.stringReflection i (c.stringHead i x) = c.stringTail i x := by
  have hrefl := c.fIter_eq_some_stringReflection i (x := c.stringHead i x) (by simp)
  rw [c.ε_stringHead i x, Nat.sub_zero, c.fIter_φ_eq_some_stringTail i (c.stringHead i x),
    c.stringTail_stringHead i x] at hrefl
  exact (Option.some.inj hrefl).symm

/-- Kashiwara's `i`-string reflection sends `c.stringTail i x` to `c.stringHead i x`. -/
theorem stringReflection_stringTail (i : b.support) (x : B) :
    c.stringReflection i (c.stringTail i x) = c.stringHead i x := by
  rw [← c.stringReflection_stringHead i x, c.stringReflection_stringReflection]

/-! ### Raising string saturation and full raising word closure -/

/-- Raising `i`-string saturation $\mathcal{E}_i(S) = \{y \in B \mid \exists x \in S, \exists n \in
\mathbb{N}, \tilde{e}_i^n(x) = y\}$ of a subset `S : Set B`. -/
def stringRaiseSaturate (i : b.support) (S : Set B) : Set B :=
  {y : B | ∃ x ∈ S, ∃ n : ℕ, c.eIter i n x = some y}

theorem stringRaiseSaturate_def (i : b.support) (S : Set B) :
    c.stringRaiseSaturate i S = {y : B | ∃ x ∈ S, ∃ n : ℕ, c.eIter i n x = some y} := (rfl)

@[simp, grind =] theorem mem_stringRaiseSaturate_iff {i : b.support} {S : Set B} {y : B} :
    y ∈ c.stringRaiseSaturate i S ↔ ∃ x ∈ S, ∃ n : ℕ, c.eIter i n x = some y := Iff.rfl

/-- Every subset `S` is contained in `c.stringRaiseSaturate i S`. -/
theorem subset_stringRaiseSaturate (i : b.support) (S : Set B) : S ⊆ c.stringRaiseSaturate i S :=
  fun x hx ↦ ⟨x, hx, 0, c.eIter_zero x⟩

/-- Raising `i`-string saturation is monotone. -/
theorem stringRaiseSaturate_mono (i : b.support) {S T : Set B} (h : S ⊆ T) :
    c.stringRaiseSaturate i S ⊆ c.stringRaiseSaturate i T :=
  fun _ ⟨x, hx, n, hn⟩ ↦ ⟨x, h hx, n, hn⟩

@[simp, grind =] theorem stringRaiseSaturate_empty (i : b.support) :
    c.stringRaiseSaturate i ∅ = ∅ := by ext y; simp

@[simp, grind =] theorem stringRaiseSaturate_univ (i : b.support) :
    c.stringRaiseSaturate i Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (c.subset_stringRaiseSaturate i Set.univ)

/-- Raising `i`-string saturation distributes over binary unions. -/
theorem stringRaiseSaturate_union (i : b.support) (S T : Set B) :
    c.stringRaiseSaturate i (S ∪ T) = c.stringRaiseSaturate i S ∪ c.stringRaiseSaturate i T := by
  ext y; grind

@[simp, grind =] theorem stringRaiseSaturate_stringRaiseSaturate (i : b.support) (S : Set B) :
    c.stringRaiseSaturate i (c.stringRaiseSaturate i S) = c.stringRaiseSaturate i S := by
  refine Set.Subset.antisymm (fun z ⟨y, ⟨x, hx, m, hm⟩, n, hn⟩ ↦ ?_)
    (c.subset_stringRaiseSaturate i _)
  exact ⟨x, hx, m + n, by rw [c.eIter_add_demazure i m n x, hm, Option.bind_some, hn]⟩

/-- Raising `i`-string saturation `c.stringRaiseSaturate i S` is closed under `c.e i`. -/
theorem e_closed_stringRaiseSaturate (i : b.support) (S : Set B) ⦃x y : B⦄
    (hx : x ∈ c.stringRaiseSaturate i S) (he : c.e i x = some y) :
    y ∈ c.stringRaiseSaturate i S := by
  obtain ⟨w, hw, n, hwx⟩ := hx
  exact ⟨w, hw, n + 1, by rw [c.eIter_succ' n w, hwx, Option.bind_some, he]⟩

/-- `c.stringRaiseSaturate i S ⊆ S` holds if and only if `S` is closed under `c.e i`. -/
theorem stringRaiseSaturate_subset_iff (i : b.support) (S : Set B) :
    c.stringRaiseSaturate i S ⊆ S ↔ ∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S :=
  ⟨fun hsub x y hx he ↦ hsub ⟨x, hx, 1, by simpa using he⟩,
    fun he _ ⟨x, hx, _, hxy⟩ ↦ c.mem_of_eIter_eq_some_of_e_closed he hx hxy⟩

/-- Full raising word closure $\mathcal{E}(S) = \{y \in B \mid \exists x \in S, \exists w,
\tilde{e}_w(x) = y\}$ of `S : Set B` under all simple-root raising operators. -/
def raiseClosure (S : Set B) : Set B :=
  {y : B | ∃ x ∈ S, ∃ w : List b.support, c.eWord w x = some y}

theorem raiseClosure_def (S : Set B) :
    c.raiseClosure S = {y : B | ∃ x ∈ S, ∃ w : List b.support, c.eWord w x = some y} := (rfl)

@[simp, grind =] theorem mem_raiseClosure_iff {S : Set B} {y : B} :
    y ∈ c.raiseClosure S ↔ ∃ x ∈ S, ∃ w : List b.support, c.eWord w x = some y := Iff.rfl

/-- Lowering-word characterization: `y ∈ c.raiseClosure S` iff some `c.fWord w y` lands in `S`. -/
theorem mem_raiseClosure_iff_exists_fWord {S : Set B} {y : B} :
    y ∈ c.raiseClosure S ↔ ∃ x ∈ S, ∃ w : List b.support, c.fWord w y = some x :=
  ⟨fun ⟨x, hx, w, hw⟩ ↦ ⟨x, hx, w.reverse, c.eWord_eq_some_iff.mp hw⟩,
    fun ⟨x, hx, w, hw⟩ ↦ ⟨x, hx, w.reverse, c.fWord_eq_some_iff.mp hw⟩⟩

/-- Every subset `S` is contained in `c.raiseClosure S`. -/
theorem subset_raiseClosure (S : Set B) : S ⊆ c.raiseClosure S :=
  fun x hx ↦ ⟨x, hx, [], c.eWord_nil x⟩

/-- Raising word closure is monotone. -/
theorem raiseClosure_mono {S T : Set B} (h : S ⊆ T) :
    c.raiseClosure S ⊆ c.raiseClosure T := fun _ ⟨x, hx, w, hw⟩ ↦ ⟨x, h hx, w, hw⟩

@[simp, grind =] theorem raiseClosure_empty : c.raiseClosure ∅ = ∅ := by ext y; simp

@[simp, grind =] theorem raiseClosure_univ : c.raiseClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (c.subset_raiseClosure Set.univ)

/-- Raising word closure distributes over binary unions. -/
theorem raiseClosure_union (S T : Set B) :
    c.raiseClosure (S ∪ T) = c.raiseClosure S ∪ c.raiseClosure T := by ext y; grind

/-- Raising word closure distributes over indexed unions. -/
theorem raiseClosure_iUnion {κ : Sort*} (S : κ → Set B) :
    c.raiseClosure (⋃ k, S k) = ⋃ k, c.raiseClosure (S k) := by
  ext y; simp only [mem_raiseClosure_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨k, hx⟩, w, hw⟩ ↦ ⟨k, x, hx, w, hw⟩, fun ⟨k, x, hx, w, hw⟩ ↦ ⟨x, ⟨k, hx⟩, w, hw⟩⟩

@[simp, grind =] theorem raiseClosure_raiseClosure (S : Set B) :
    c.raiseClosure (c.raiseClosure S) = c.raiseClosure S := by
  refine Set.Subset.antisymm (fun z ⟨y, ⟨x, hx, v, hv⟩, w, hw⟩ ↦ ?_) (c.subset_raiseClosure _)
  exact ⟨x, hx, v ++ w, by rw [c.eWord_append v w x, hv, Option.bind_some, hw]⟩

/-- Raising word closure `c.raiseClosure S` is closed under `c.e i` for every simple root `i`. -/
theorem mem_raiseClosure_of_e_eq_some {S : Set B} {i : b.support} {x y : B}
    (hx : x ∈ c.raiseClosure S) (he : c.e i x = some y) : y ∈ c.raiseClosure S :=
  let ⟨x₀, hx₀, w, hw⟩ := hx
  ⟨x₀, hx₀, w ++ [i], by rw [c.eWord_append w [i] x₀, hw, Option.bind_some, c.eWord_singleton, he]⟩

/-- A subset `S` equals `c.raiseClosure S` if and only if `S` is closed under every `c.e i`. -/
theorem raiseClosure_eq_self_iff (S : Set B) :
    c.raiseClosure S = S ↔ ∀ ⦃i : b.support⦄ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S := by
  refine ⟨fun h i x y hx he ↦ ?_, fun he ↦ Set.Subset.antisymm ?_ (c.subset_raiseClosure S)⟩
  · rw [← h] at hx ⊢; exact c.mem_raiseClosure_of_e_eq_some hx he
  · rintro y ⟨x, hx, w, hw⟩
    induction w generalizing x with
    | nil => rw [eWord_nil, Option.some.injEq] at hw; exact hw ▸ hx
    | cons _ _ ih =>
      obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp (c.eWord_cons _ _ x ▸ hw)
      exact ih z (he hx hz) hy

end TailAndRaise

/-! ### Uniqueness of strict morphisms and strict isomorphisms on highest-generated crystals -/

section UniqueHighestRigidity

variable {ι X Y B B' : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

@[simp, grind =] theorem StrictHom.eWord_apply (ψ : StrictHom c d) (w : List b.support) (x : B) :
    d.eWord w (ψ x) = (c.eWord w x).map ψ := by
  induction w generalizing x with
  | nil => simp
  | cons i _ ih => rw [eWord_cons, eWord_cons, ψ.e_apply]; cases c.e i x <;> simp [ih]

@[simp, grind =] theorem StrictHom.fWord_apply (ψ : StrictHom c d) (w : List b.support) (x : B) :
    d.fWord w (ψ x) = (c.fWord w x).map ψ := by
  induction w generalizing x with
  | nil => simp
  | cons i _ ih => rw [fWord_cons, fWord_cons, ψ.f_apply]; cases c.f i x <;> simp [ih]

/-- **Rigidity of strict morphisms from a unique highest element**: on a finite normal crystal `c`
over a finite reduced root datum with unique highest element `h`, strict morphisms agreeing on `h`
are equal everywhere. -/
theorem StrictHom.eq_of_unique_highest [Finite ι] [P.IsReduced] [Finite B] {h : B}
    (hh : ∀ x, (∀ i, c.e i x = none) → x = h) {ψ₁ ψ₂ : StrictHom c d}
    (hψ : ψ₁ h = ψ₂ h) : ψ₁ = ψ₂ := by
  ext x; obtain ⟨w, hw⟩ := c.exists_fWord_eq_some_of_unique_highest hh x
  have h₁ := ψ₁.fWord_apply w h; have h₂ := ψ₂.fWord_apply w h
  rw [hψ, hw, Option.map_some] at h₁; rw [hw, Option.map_some] at h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- **Uniqueness of strict isomorphisms from a unique highest element**: if `c` is a finite normal
crystal over a finite reduced root datum with unique highest element `h`, then any two
`ψ₁ ψ₂ : StrictIso c d` are equal. -/
theorem StrictIso.eq_of_unique_highest [Finite ι] [P.IsReduced] [Finite B] {h : B}
    (hh : ∀ x, (∀ i, c.e i x = none) → x = h) (ψ₁ ψ₂ : StrictIso c d) : ψ₁ = ψ₂ := by
  obtain ⟨_, y, _, hy⟩ := c.exists_eWord_eq_some_highest h
  have hh_high : ∀ i, c.e i h = none := hh y hy ▸ hy
  have hsymm : ψ₂.symm (ψ₁ h) = h := hh _ fun i ↦ by simp [hh_high i]
  have hψ : ψ₁.toStrictHom h = ψ₂.toStrictHom h := by
    simp only [coe_toStrictHom]
    exact (ψ₂.apply_symm_apply (ψ₁ h)).symm.trans (congrArg ψ₂ hsymm)
  ext x; simpa using DFunLike.congr_fun (StrictHom.eq_of_unique_highest hh hψ) x

end UniqueHighestRigidity

/-! ### Levi branching graphs and preservation of Demazure string properties -/

section LeviBranching

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-- The **Levi crystal graph** of `c` with respect to `J : Set b.support`: two elements are
adjacent when some `c.e i` with `i ∈ J` sends one to the other. -/
def leviGraph (J : Set b.support) : SimpleGraph B :=
  SimpleGraph.fromRel fun x y ↦ ∃ i ∈ J, c.e i x = some y

theorem leviGraph_def (J : Set b.support) :
    c.leviGraph J = SimpleGraph.fromRel fun x y ↦ ∃ i ∈ J, c.e i x = some y := (rfl)

/-- Adjacency characterization in `c.leviGraph J`. -/
theorem leviGraph_adj_iff {J : Set b.support} {x y : B} :
    (c.leviGraph J).Adj x y ↔ ∃ i ∈ J, c.e i x = some y ∨ c.e i y = some x := by
  simp only [leviGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, .inl hx⟩)
      (fun ⟨i, hi, hy⟩ ↦ ⟨i, hi, .inr hy⟩),
    fun ⟨i, hi, h⟩ ↦ ⟨fun hxy ↦ (hxy ▸ h).elim c.e_ne_some_self c.e_ne_some_self,
      h.elim (fun hx ↦ .inl ⟨i, hi, hx⟩) (fun hy ↦ .inr ⟨i, hi, hy⟩)⟩⟩

/-- Raising along `c.e i` (`i ∈ J`) gives an edge in `c.leviGraph J`. -/
theorem leviGraph_adj_of_e_eq_some {J : Set b.support} {i : b.support} (hi : i ∈ J) {x y : B}
    (h : c.e i x = some y) : (c.leviGraph J).Adj x y := c.leviGraph_adj_iff.mpr ⟨i, hi, .inl h⟩

/-- Lowering along `c.f i` (`i ∈ J`) gives an edge in `c.leviGraph J`. -/
theorem leviGraph_adj_of_f_eq_some {J : Set b.support} {i : b.support} (hi : i ∈ J) {x y : B}
    (h : c.f i x = some y) : (c.leviGraph J).Adj x y :=
  c.leviGraph_adj_iff.mpr ⟨i, hi, .inr (c.f_eq_some_iff.mp h)⟩

/-- Over `Set.univ`, `c.leviGraph Set.univ` agrees with `c.graph`. -/
@[simp, grind =] theorem leviGraph_univ : c.leviGraph Set.univ = c.graph := by
  ext x y; simp [leviGraph_adj_iff, graph_adj_iff]

/-- Every connected component `C` of `c.leviGraph J` has support closed under `c.e i` (`i ∈ J`). -/
theorem mem_leviComponent_supp_of_e_eq_some {J : Set b.support}
    (C : (c.leviGraph J).ConnectedComponent) {i : b.support} (hi : i ∈ J) {x y : B}
    (hx : x ∈ C.supp) (he : c.e i x = some y) : y ∈ C.supp :=
  C.mem_supp_of_adj_mem_supp hx (c.leviGraph_adj_of_e_eq_some hi he)

/-- Every connected component `C` of `c.leviGraph J` has support closed under `c.f i` (`i ∈ J`). -/
theorem mem_leviComponent_supp_of_f_eq_some {J : Set b.support}
    (C : (c.leviGraph J).ConnectedComponent) {i : b.support} (hi : i ∈ J) {x y : B}
    (hx : x ∈ C.supp) (hf : c.f i x = some y) : y ∈ C.supp :=
  C.mem_supp_of_adj_mem_supp hx (c.leviGraph_adj_of_f_eq_some hi hf)

/-- The support `C.supp` of any `J`-Levi connected component satisfies `c.HasDemazureStringProp i`
for every `i ∈ J`. -/
theorem hasDemazureStringProp_leviComponent_supp {J : Set b.support}
    (C : (c.leviGraph J).ConnectedComponent) {i : b.support} (hi : i ∈ J) :
    c.HasDemazureStringProp i C.supp := (c.hasDemazureStringProp_iff).mpr
  ⟨fun _ _ hx he ↦ c.mem_leviComponent_supp_of_e_eq_some C hi hx he,
    fun _ _ hx _ hf ↦ c.mem_leviComponent_supp_of_f_eq_some C hi hx hf⟩

end LeviBranching

/-- **Preservation of Kashiwara's Demazure `i`-string property under Levi branching**: if
`c.HasDemazureStringProp i S` holds and `i ∈ J`, then `c.HasDemazureStringProp i (S ∩ C.supp)`
holds for every connected component `C` of `c.leviGraph J`. -/
theorem HasDemazureStringProp.inter_leviComponent_supp {ι X Y B : Type*} [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base} {c : NormalCrystal P b B}
    {J : Set b.support} {i : b.support} {S : Set B} (hS : c.HasDemazureStringProp i S)
    (hi : i ∈ J) (C : (c.leviGraph J).ConnectedComponent) :
    c.HasDemazureStringProp i (S ∩ C.supp) :=
  HasDemazureStringProp.inter c hS (c.hasDemazureStringProp_leviComponent_supp C hi)

/-! ### Tensor-product Demazure string property and lowering saturation identities -/

section TensorDemazure

variable {ι X Y B₁ B₂ : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {c : NormalCrystal P b B₁} {d : NormalCrystal P b B₂}

/-- **Demazure `i`-string property for `{h₁} ×ˢ S₂`**: if `c.e i h₁ = none` and
`d.HasDemazureStringProp i S₂` holds, then `(c.tensor d).HasDemazureStringProp i ({h₁} ×ˢ S₂)`. -/
theorem hasDemazureStringProp_singleton_prod {i : b.support} {h₁ : B₁} {S₂ : Set B₂}
    (hh₁ : c.e i h₁ = none) (hS₂ : d.HasDemazureStringProp i S₂) :
    (c.tensor d).HasDemazureStringProp i ({h₁} ×ˢ S₂) := by
  obtain ⟨he₂, hf₂⟩ := (d.hasDemazureStringProp_iff).mp hS₂
  refine ((c.tensor d).hasDemazureStringProp_iff).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨rfl : x = h₁, hy⟩ he
    by_cases hle : d.ε i y ≤ c.φ i x
    · rw [tensor_e_of_le hle, hh₁, Option.map_none] at he; cases he
    · rw [tensor_e_of_lt (Nat.lt_of_not_ge hle)] at he
      obtain ⟨z, hz, hpair⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨rfl, he₂ hy hz⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨rfl : x = h₁, hy⟩ hne hf
    have hlt : c.φ i x < d.ε i y := by
      by_contra hge
      exact hne (by rw [tensor_e_of_le (Nat.le_of_not_lt hge), hh₁, Option.map_none])
    have hey_ne : d.e i y ≠ none := d.e_ne_none_iff.mpr (by omega)
    rw [tensor_f_of_le hlt.le] at hf
    obtain ⟨z, hz, hpair⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨rfl, hf₂ hy hey_ne hz⟩

private lemma mem_and_e_ne_none_of_fIter {i : b.support} {S₁ : Set B₁}
    (hf₁ : ∀ ⦃x z : B₁⦄, x ∈ S₁ → c.e i x ≠ none → c.f i x = some z → z ∈ S₁)
    {n : ℕ} {x z : B₁} (hx : x ∈ S₁) (hne : c.e i x ≠ none) (hz : c.fIter i n x = some z) :
    z ∈ S₁ ∧ c.e i z ≠ none := by
  induction n generalizing x with
  | zero => rw [fIter_zero, Option.some.injEq] at hz; exact hz ▸ ⟨hx, hne⟩
  | succ _ ih =>
    obtain ⟨w, hxw, hwz⟩ := Option.bind_eq_some_iff.mp (c.fIter_succ _ x ▸ hz)
    have hεx : c.ε i x ≠ 0 := c.e_ne_none_iff.mp hne
    have hεw := c.ε_of_f_eq_some hxw
    exact ih (hf₁ hx hne hxw) (c.e_ne_none_iff.mpr (by omega)) hwz

/-- **Forced `f i`-closedness of the right tensor factor**: if `S₁`, `S₂`, and `S₁ ×ˢ S₂` all
satisfy `HasDemazureStringProp i`, and `∃ x ∈ S₁, c.e i x ≠ none`, then `S₂` is closed under
`d.f i`. -/
theorem f_closed_of_hasDemazureStringProp_prod {i : b.support} {S₁ : Set B₁} {S₂ : Set B₂}
    (hS₁ : c.HasDemazureStringProp i S₁) (hS₂ : d.HasDemazureStringProp i S₂)
    (hprod : (c.tensor d).HasDemazureStringProp i (S₁ ×ˢ S₂))
    (hex : ∃ x ∈ S₁, c.e i x ≠ none) :
    ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.f i y = some y' → y' ∈ S₂ := by
  obtain ⟨_, hf₁⟩ := (c.hasDemazureStringProp_iff).mp hS₁
  obtain ⟨_, hf₂⟩ := (d.hasDemazureStringProp_iff).mp hS₂
  obtain ⟨_, hfprod⟩ := ((c.tensor d).hasDemazureStringProp_iff).mp hprod
  intro y y' hy hfy
  by_cases hey : d.e i y = none
  · obtain ⟨x₀, hx₀, hne₀⟩ := hex
    obtain ⟨hx_tail, hne_tail⟩ :=
      mem_and_e_ne_none_of_fIter hf₁ hx₀ hne₀ (c.fIter_φ_eq_some_stringTail i x₀)
    have hεy : d.ε i y = 0 := d.ε_eq_zero_iff.mpr hey
    have hφt : c.φ i (c.stringTail i x₀) = 0 := c.φ_stringTail i x₀
    have he_pair : (c.tensor d).e i (c.stringTail i x₀, y) ≠ none := by
      rw [tensor_e_of_le (by omega), Option.ne_none_iff_exists']
      obtain ⟨x₁, hx₁⟩ := Option.ne_none_iff_exists'.mp hne_tail
      exact ⟨(x₁, y), by simp [hx₁]⟩
    have hf_pair : (c.tensor d).f i (c.stringTail i x₀, y) = some (c.stringTail i x₀, y') := by
      rw [tensor_f_of_le (by omega), hfy, Option.map_some]
    exact (hfprod ⟨hx_tail, hy⟩ he_pair hf_pair).2
  · exact hf₂ hy hey hfy

private lemma tensor_fIter_mem_stringSaturate_prod {i : b.support} {S₁ : Set B₁} {S₂ : Set B₂}
    (hf₂ : ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.f i y = some y' → y' ∈ S₂)
    {n : ℕ} {p q : B₁ × B₂} (hp : p ∈ c.stringSaturate i S₁ ×ˢ S₂)
    (h : (c.tensor d).fIter i n p = some q) : q ∈ c.stringSaturate i S₁ ×ˢ S₂ := by
  induction n generalizing p with
  | zero => rw [fIter_zero, Option.some.injEq] at h; exact h ▸ hp
  | succ _ ih =>
    obtain ⟨r, hpr, hrq⟩ := Option.bind_eq_some_iff.mp ((c.tensor d).fIter_succ _ p ▸ h)
    refine ih ?_ hrq; obtain ⟨p₁, p₂⟩ := p; obtain ⟨hp₁, hp₂⟩ := hp
    by_cases hlt : d.ε i p₂ < c.φ i p₁
    · rw [tensor_f_of_lt hlt] at hpr
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hpr
      obtain ⟨w, hw, m, hwm⟩ := (c.mem_stringSaturate_iff).mp hp₁
      exact ⟨(c.mem_stringSaturate_iff).mpr
        ⟨w, hw, m + 1, by rw [c.fIter_succ' m w, hwm, Option.bind_some, hz]⟩, hp₂⟩
    · rw [tensor_f_of_le (Nat.le_of_not_lt hlt)] at hpr
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hpr; exact ⟨hp₁, hf₂ hp₂ hz⟩

private lemma tensor_eIter_stringHead_fst_and_mem_snd {i : b.support} {S₂ : Set B₂}
    (he₂ : ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.e i y = some y' → y' ∈ S₂)
    {n : ℕ} {p q : B₁ × B₂} (hp₂ : p.2 ∈ S₂) (h : (c.tensor d).eIter i n p = some q) :
    c.stringHead i q.1 = c.stringHead i p.1 ∧ q.2 ∈ S₂ := by
  induction n generalizing p with
  | zero => rw [eIter_zero, Option.some.injEq] at h; exact h ▸ ⟨rfl, hp₂⟩
  | succ _ ih =>
    obtain ⟨r, hpr, hrq⟩ := Option.bind_eq_some_iff.mp ((c.tensor d).eIter_succ _ p ▸ h)
    obtain ⟨p₁, p₂⟩ := p; dsimp only at hp₂ ⊢
    by_cases hle : d.ε i p₂ ≤ c.φ i p₁
    · rw [tensor_e_of_le hle] at hpr
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hpr
      obtain ⟨hhead, hq₂⟩ := ih (p := (z, p₂)) hp₂ hrq
      exact ⟨hhead.trans (c.stringHead_of_e_eq_some i hz), hq₂⟩
    · rw [tensor_e_of_lt (Nat.lt_of_not_ge hle)] at hpr
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hpr
      exact ih (p := (p₁, z)) (he₂ hp₂ hz) hrq

/-- **Lowering `i`-string saturation of a product with an `(e i, f i)`-closed factor**: if `S₁` is
closed under `c.e i` and `S₂` is closed under both `d.e i` and `d.f i`, then
`(c.tensor d).stringSaturate i (S₁ ×ˢ S₂) = c.stringSaturate i S₁ ×ˢ S₂`. -/
theorem stringSaturate_prod_of_e_closed_of_ef_closed {i : b.support} {S₁ : Set B₁} {S₂ : Set B₂}
    (he₁ : ∀ ⦃x x' : B₁⦄, x ∈ S₁ → c.e i x = some x' → x' ∈ S₁)
    (he₂ : ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.e i y = some y' → y' ∈ S₂)
    (hf₂ : ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.f i y = some y' → y' ∈ S₂) :
    (c.tensor d).stringSaturate i (S₁ ×ˢ S₂) = c.stringSaturate i S₁ ×ˢ S₂ := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) ?_
  · obtain ⟨p, ⟨hp₁, hp₂⟩, _, hpq⟩ := ((c.tensor d).mem_stringSaturate_iff).mp hq
    exact tensor_fIter_mem_stringSaturate_prod hf₂ ⟨c.subset_stringSaturate i S₁ hp₁, hp₂⟩ hpq
  · rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    obtain ⟨x₀, hx₀, _, hx₀x'⟩ := (c.mem_stringSaturate_iff).mp hx'
    let u := (c.tensor d).stringHead i (x', y')
    obtain ⟨hu₁_head, hu₂⟩ := tensor_eIter_stringHead_fst_and_mem_snd he₂ hy'
      ((c.tensor d).eIter_ε_eq_some_stringHead i (x', y'))
    have hεu : (c.tensor d).ε i u = 0 := (c.tensor d).ε_stringHead i (x', y')
    rw [tensor_ε] at hεu
    have hu₁_e : c.e i u.1 = none := c.ε_eq_zero_iff.mp (by omega)
    have hu₁_eq : u.1 = c.stringHead i x₀ := by
      rw [← c.stringHead_eq_of_e_eq_none i hu₁_e, hu₁_head, c.stringHead_of_fIter_eq_some i hx₀x']
    exact ((c.tensor d).mem_stringSaturate_iff).mpr ⟨u, ⟨hu₁_eq ▸
      c.stringHead_mem_of_e_closed he₁ hx₀, hu₂⟩, _, (c.tensor d).fIter_ε_stringHead i (x', y')⟩

/-- **Iterated word saturation of a product with a Levi-closed factor**: if each intermediate suffix
saturation `c.wordSaturate (ω.drop (k + 1)) S₁` is closed under `c.e ω[k]`, and `S₂` is closed
under `d.e i` and `d.f i` for every `i ∈ ω`, then
`(c.tensor d).wordSaturate ω (S₁ ×ˢ S₂) = c.wordSaturate ω S₁ ×ˢ S₂`. -/
theorem wordSaturate_prod_of_forall_ef_closed {ω : List b.support} {S₁ : Set B₁} {S₂ : Set B₂}
    (he₁ : ∀ k (hk : k < ω.length),
      ∀ ⦃x x' : B₁⦄, x ∈ c.wordSaturate (ω.drop (k + 1)) S₁ →
        c.e ω[k] x = some x' → x' ∈ c.wordSaturate (ω.drop (k + 1)) S₁)
    (he₂ : ∀ i ∈ ω, ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.e i y = some y' → y' ∈ S₂)
    (hf₂ : ∀ i ∈ ω, ∀ ⦃y y' : B₂⦄, y ∈ S₂ → d.f i y = some y' → y' ∈ S₂) :
    (c.tensor d).wordSaturate ω (S₁ ×ˢ S₂) = c.wordSaturate ω S₁ ×ˢ S₂ := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have h0 : ∀ ⦃x x' : B₁⦄, x ∈ c.wordSaturate ω S₁ → c.e i x = some x' →
        x' ∈ c.wordSaturate ω S₁ := by simpa using he₁ 0 (Nat.zero_lt_succ _)
    have htail : ∀ k (hk : k < ω.length),
        ∀ ⦃x x' : B₁⦄, x ∈ c.wordSaturate (ω.drop (k + 1)) S₁ →
          c.e ω[k] x = some x' → x' ∈ c.wordSaturate (ω.drop (k + 1)) S₁ :=
      fun k hk ↦ by simpa using he₁ (k + 1) (Nat.succ_lt_succ hk)
    rw [wordSaturate_cons, ih htail (fun j hj ↦ he₂ j (List.mem_cons_of_mem i hj))
        (fun j hj ↦ hf₂ j (List.mem_cons_of_mem i hj)),
      stringSaturate_prod_of_e_closed_of_ef_closed h0 (he₂ i List.mem_cons_self)
        (hf₂ i List.mem_cons_self), ← wordSaturate_cons]

end TensorDemazure

/-! ### Rank-one symmetric-square crystal benchmarks and sharpness witnesses -/

section Witnesses

open DynkinType

private lemma typeA1SymSqCrystal_e_zero (i : (typeASimplyConnectedBase 1).support) :
    typeA1SymSqCrystal.e i 0 = none := typeA1SymSqCrystal.ε_eq_zero_iff.mp (by simp)

private lemma typeA1SymSqCrystal_e_of_val (i : (typeASimplyConnectedBase 1).support)
    {x y : Fin 3} (hx : x.1 = y.1 + 1) : typeA1SymSqCrystal.e i x = some y := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp
    ((typeA1SymSqCrystal.e_ne_none_iff (i := i) (x := x)).mpr (by simp [hx]))
  have hε := typeA1SymSqCrystal.ε_of_e_eq_some hz; simp only [typeA1SymSqCrystal_ε] at hε
  have hzy : z = y := Fin.ext (by omega)
  exact hzy ▸ hz

private lemma typeA1SymSqCrystal_f_of_val (i : (typeASimplyConnectedBase 1).support)
    {x y : Fin 3} (hy : y.1 = x.1 + 1) : typeA1SymSqCrystal.f i x = some y :=
  typeA1SymSqCrystal.f_eq_some_iff.mpr (typeA1SymSqCrystal_e_of_val i hy)

/-- Positive witness for `stringTail`: the string tail of `0` in `typeA1SymSqCrystal` is `2`. -/
theorem stringTail_typeA1SymSqCrystal_zero :
    typeA1SymSqCrystal.stringTail typeA1SimpleRoot 0 = 2 := by
  have hf2 : typeA1SymSqCrystal.fIter typeA1SimpleRoot 2 0 = some 2 := by
    rw [typeA1SymSqCrystal.fIter_succ 1 0, typeA1SymSqCrystal_f_of_val _ (y := 1) rfl,
      Option.bind_some, fIter_one, typeA1SymSqCrystal_f_of_val _ (y := 2) rfl]
  have htail := typeA1SymSqCrystal.fIter_φ_eq_some_stringTail typeA1SimpleRoot 0
  simp only [typeA1SymSqCrystal_φ, Fin.val_zero, Nat.sub_zero] at htail
  exact Option.some.inj (htail.symm.trans hf2)

/-- Positive witness for `raiseClosure`: `raiseClosure {2} = Set.univ` in `typeA1SymSqCrystal`. -/
theorem raiseClosure_typeA1SymSqCrystal_singleton_two :
    typeA1SymSqCrystal.raiseClosure ({2} : Set (Fin 3)) = Set.univ := by
  ext ⟨_ | _ | _ | n, hn⟩ <;>
    simp only [mem_raiseClosure_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_univ, iff_true]
  · exact ⟨[typeA1SimpleRoot, typeA1SimpleRoot], by
      rw [eWord_cons, typeA1SymSqCrystal_e_of_val _ (y := 1) rfl, Option.bind_some,
        eWord_singleton, typeA1SymSqCrystal_e_of_val _ (y := 0) rfl]; rfl⟩
  · exact ⟨[typeA1SimpleRoot], by rw [eWord_singleton]; exact typeA1SymSqCrystal_e_of_val _ rfl⟩
  · exact ⟨[], typeA1SymSqCrystal.eWord_nil 2⟩
  · omega

/-- Negative witness for `raiseClosure`: `2 ∉ raiseClosure {1}` in `typeA1SymSqCrystal`. -/
theorem not_mem_raiseClosure_typeA1SymSqCrystal_singleton_one :
    (2 : Fin 3) ∉ typeA1SymSqCrystal.raiseClosure ({1} : Set (Fin 3)) := by
  rintro ⟨x, rfl : x = 1, _ | ⟨i, w⟩, hw⟩
  · simp at hw
  · rw [eWord_cons, typeA1SymSqCrystal_e_of_val _ (y := 0) rfl, Option.bind_some,
      typeA1SymSqCrystal.eWord_eq_some_iff_of_highest typeA1SymSqCrystal_e_zero] at hw; simp at hw

/-- Non-vacuity witness for `StrictIso.eq_of_unique_highest`: every strict crystal automorphism of
`typeA1SymSqCrystal` equals `StrictIso.refl typeA1SymSqCrystal`. -/
theorem strictIso_typeA1SymSqCrystal_eq_refl
    (ψ : StrictIso typeA1SymSqCrystal typeA1SymSqCrystal) :
    ψ = StrictIso.refl typeA1SymSqCrystal := by
  have : (typeASimplyConnectedRootDatum 1).IsReduced :=
    (typeASimplyConnectedRootDatum 1).isReduced_of_pairing_comm
      (pairing_typeASimplyConnectedRootDatum_comm (n := 1))
  refine StrictIso.eq_of_unique_highest (h := (0 : Fin 3)) (fun x hx ↦ ?_) ψ _
  have hε := typeA1SymSqCrystal.ε_eq_zero_iff.mpr (hx typeA1SimpleRoot)
  simp only [typeA1SymSqCrystal_ε] at hε; exact Fin.ext hε

/-- Positive tensor Demazure witness on `typeA1SymSqCrystal.tensor typeA1SymSqCrystal`. -/
theorem hasDemazureStringProp_typeA1SymSqCrystal_singleton_prod_singleton :
    (typeA1SymSqCrystal.tensor typeA1SymSqCrystal).HasDemazureStringProp typeA1SimpleRoot
      (({0} : Set (Fin 3)) ×ˢ ({0} : Set (Fin 3))) :=
  hasDemazureStringProp_singleton_prod (typeA1SymSqCrystal_e_zero typeA1SimpleRoot)
    hasDemazureStringProp_typeA1SymSqCrystal_singleton

/-- Negative tensor Demazure witness (via `f_closed_of_hasDemazureStringProp_prod`): `Set.univ ×ˢ
{0}` fails `HasDemazureStringProp` in `typeA1SymSqCrystal.tensor typeA1SymSqCrystal`. -/
theorem not_hasDemazureStringProp_typeA1SymSqCrystal_univ_prod_singleton :
    ¬ (typeA1SymSqCrystal.tensor typeA1SymSqCrystal).HasDemazureStringProp typeA1SimpleRoot
        (Set.univ ×ˢ ({0} : Set (Fin 3))) := fun hprod ↦ by
  have hf := f_closed_of_hasDemazureStringProp_prod
    (typeA1SymSqCrystal.hasDemazureStringProp_univ typeA1SimpleRoot)
    hasDemazureStringProp_typeA1SymSqCrystal_singleton hprod
    ⟨1, Set.mem_univ 1, by rw [typeA1SymSqCrystal_e_of_val _ (y := 0) rfl]; simp⟩
  have h1 := hf (Set.mem_singleton 0) (typeA1SymSqCrystal_f_of_val _ (y := 1) rfl)
  simp at h1

/-- Sharpness witness for `stringSaturate_prod_of_e_closed_of_ef_closed`: without `f`-closedness of
`S₂`, lowering saturation of `{0} ×ˢ {0}` strictly exceeds `(stringSaturate {0}) ×ˢ {0}`. -/
theorem stringSaturate_typeA1SymSqCrystal_singleton_prod_singleton_ne :
    (typeA1SymSqCrystal.tensor typeA1SymSqCrystal).stringSaturate typeA1SimpleRoot
        (({0} : Set (Fin 3)) ×ˢ ({0} : Set (Fin 3))) ≠
      typeA1SymSqCrystal.stringSaturate typeA1SimpleRoot ({0} : Set (Fin 3)) ×ˢ
        ({0} : Set (Fin 3)) := fun heq ↦ by
  let T := typeA1SymSqCrystal.tensor typeA1SymSqCrystal
  have hmem : ((2 : Fin 3), (1 : Fin 3)) ∈
      T.stringSaturate typeA1SimpleRoot (({0} : Set (Fin 3)) ×ˢ ({0} : Set (Fin 3))) := by
    refine (T.mem_stringSaturate_iff).mpr ⟨(0, 0), ⟨rfl, rfl⟩, 3, ?_⟩
    rw [T.fIter_succ 2 (0, 0), tensor_f_of_lt (by simp), typeA1SymSqCrystal_f_of_val _ (y := 1) rfl,
      Option.map_some, Option.bind_some, T.fIter_succ 1 (1, 0), tensor_f_of_lt (by simp),
      typeA1SymSqCrystal_f_of_val _ (y := 2) rfl, Option.map_some, Option.bind_some, fIter_one,
      tensor_f_of_le (by simp), typeA1SymSqCrystal_f_of_val _ (y := 1) rfl, Option.map_some]
  rw [heq] at hmem; exact absurd hmem.2 (by simp)

end Witnesses

end TauCeti.NormalCrystal
