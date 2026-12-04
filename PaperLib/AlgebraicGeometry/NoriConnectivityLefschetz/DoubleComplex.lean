/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# First-Quadrant Double Complexes, Filtered Quasi-Isomorphisms, and Total Acyclicity

This self-contained module provides elementary homological algebra for `ℕ`-graded cochain
complexes and first-quadrant double complexes of abelian groups, without spectral sequences:

1. **Cochain complexes and the exact-sequence five-lemma** (`CochainComplex0`, `CochainHom`,
   `isQuasiIso_of_shortExact`): if a morphism of short exact sequences of `ℕ`-graded cochain
   complexes is a quasi-isomorphism on the subcomplex and quotient complex, it is a
   quasi-isomorphism on the middle complex.
2. **First-quadrant double complexes and total complexes** (`DoubleComplex`, `DoubleComplex.tot`):
   for commuting differentials `dH, dV`, the total complex has degree-`m` cochains
   `∀ a b, a + b = m → D.X a b` with differential `dH + (-1)^a dV`.
3. **Filtered total quasi-isomorphisms** (`isQuasiIso_of_rowGraded_isQuasiIso`): if two double
   complexes `K, L` vanish for vertical degree `b ≥ N` and a total-complex morphism
   `φ : K.tot ⟶ L.tot` preserves the decreasing vertical filtration `F^{q₀}` and induces a
   quasi-isomorphism on every row graded piece `K.rowComplex q₀ ⟶ L.rowComplex q₀`
   (`q₀ < N`), then `φ` is a quasi-isomorphism on total complexes.
4. **Column acyclicity to total acyclicity** (`acyclicAt_tot_of_columns`): if every column
   `D.colComplex a` is acyclic at `b` whenever `a + b = m`, then `D.tot` is acyclic at `m`.
5. **Zero-horizontal splitting** (`acyclicAt_col_of_dH_zero`): if `D.dH = 0` and `D.tot` is
   acyclic at `a + b`, then `D.colComplex a` is acyclic at `b`.
-/

@[expose] public section

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 1. Elementary `ℕ`-Graded Cochain Complexes and Five-Lemma -/

/-- An `ℕ`-graded cochain complex of abelian groups. -/
structure CochainComplex0 where
  /-- The abelian group in degree `n`. -/
  X : ℕ → Type u
  /-- The abelian group structure in degree `n`. -/
  [instAddCommGroup : ∀ n, AddCommGroup (X n)]
  /-- The coboundary map `d^n : X^n → X^{n+1}`. -/
  d : ∀ n, X n →+ X (n + 1)
  /-- `d^{n+1} ∘ d^n = 0`. -/
  d_comp_d : ∀ n (x : X n), d (n + 1) (d n x) = 0

attribute [instance] CochainComplex0.instAddCommGroup

namespace CochainComplex0

/-- A degree-`n` element `x` is a cocycle if `d^n x = 0`. -/
def IsCocycle (C : CochainComplex0.{u}) (n : ℕ) (x : C.X n) : Prop :=
  C.d n x = 0

/-- A degree-`n` element `x` is a coboundary (`0` in degree `0`, or in the image of `d^{n-1}`). -/
def IsCoboundary (C : CochainComplex0.{u}) : ∀ n, C.X n → Prop
  | 0, x => x = 0
  | n + 1, x => ∃ y : C.X n, C.d n y = x

/-- Acyclicity of `C` in degree `n`: every `n`-cocycle is an `n`-coboundary. -/
def AcyclicAt (C : CochainComplex0.{u}) (n : ℕ) : Prop :=
  ∀ x : C.X n, C.IsCocycle n x → C.IsCoboundary n x

lemma isCoboundary_zero (C : CochainComplex0.{u}) (n : ℕ) : C.IsCoboundary n 0 := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩

lemma isCoboundary_add {C : CochainComplex0.{u}} {n : ℕ} {x y : C.X n}
    (hx : C.IsCoboundary n x) (hy : C.IsCoboundary n y) : C.IsCoboundary n (x + y) := by
  cases n with
  | zero =>
    rw [IsCoboundary] at hx hy ⊢
    rw [hx, hy, add_zero]
  | succ n =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ u v⟩

lemma isCoboundary_neg {C : CochainComplex0.{u}} {n : ℕ} {x : C.X n}
    (hx : C.IsCoboundary n x) : C.IsCoboundary n (-x) := by
  cases n with
  | zero =>
    rw [IsCoboundary] at hx ⊢
    rw [hx, neg_zero]
  | succ n =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨-u, map_neg _ u⟩

lemma isCoboundary_sub {C : CochainComplex0.{u}} {n : ℕ} {x y : C.X n}
    (hx : C.IsCoboundary n x) (hy : C.IsCoboundary n y) : C.IsCoboundary n (x - y) := by
  rw [sub_eq_add_neg]
  exact isCoboundary_add hx (isCoboundary_neg hy)

lemma isCocycle_of_isCoboundary {C : CochainComplex0.{u}} {n : ℕ} {x : C.X n}
    (hx : C.IsCoboundary n x) : C.IsCocycle n x := by
  cases n with
  | zero => rw [IsCocycle, hx, map_zero]
  | succ n =>
    obtain ⟨u, rfl⟩ := hx
    exact C.d_comp_d n u

end CochainComplex0

/-- A morphism of `ℕ`-graded cochain complexes of abelian groups. -/
structure CochainHom (C D : CochainComplex0.{u}) where
  /-- Degree-`n` component `f^n : C^n → D^n`. -/
  f : ∀ n, C.X n →+ D.X n
  /-- Commutation with differentials: `d_D ∘ f = f ∘ d_C`. -/
  comm : ∀ n (x : C.X n), D.d n (f n x) = f (n + 1) (C.d n x)

namespace CochainHom

lemma map_isCocycle {C D : CochainComplex0.{u}} (φ : CochainHom C D) {n : ℕ} {x : C.X n}
    (hx : C.IsCocycle n x) : D.IsCocycle n (φ.f n x) := by
  rw [CochainComplex0.IsCocycle, φ.comm, hx, map_zero]

lemma map_isCoboundary {C D : CochainComplex0.{u}} (φ : CochainHom C D) {n : ℕ} {x : C.X n}
    (hx : C.IsCoboundary n x) : D.IsCoboundary n (φ.f n x) := by
  cases n with
  | zero => rw [CochainComplex0.IsCoboundary] at hx ⊢; rw [hx, map_zero]
  | succ n =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨φ.f n u, φ.comm n u⟩

/-- `φ` induces an isomorphism on `H^n`. -/
structure IsQuasiIsoAt {C D : CochainComplex0.{u}} (φ : CochainHom C D) (n : ℕ) : Prop where
  /-- Injectivity on `H^n`. -/
  inj : ∀ x : C.X n, C.IsCocycle n x → D.IsCoboundary n (φ.f n x) → C.IsCoboundary n x
  /-- Surjectivity on `H^n`. -/
  surj : ∀ y : D.X n, D.IsCocycle n y →
    ∃ x : C.X n, C.IsCocycle n x ∧ D.IsCoboundary n (y - φ.f n x)

/-- `φ` is a quasi-isomorphism if it induces isomorphisms on `H^n` for all `n : ℕ`. -/
def IsQuasiIso {C D : CochainComplex0.{u}} (φ : CochainHom C D) : Prop :=
  ∀ n, φ.IsQuasiIsoAt n

/-- If `φ : C → D` is a quasi-isomorphism in degree `n` and `D` is acyclic at `n`, then `C` is
acyclic at `n`. -/
theorem acyclicAt_of_isQuasiIsoAt {C D : CochainComplex0.{u}} (φ : CochainHom C D) {n : ℕ}
    (hφ : φ.IsQuasiIsoAt n) (hD : D.AcyclicAt n) : C.AcyclicAt n :=
  fun x hx ↦ hφ.inj x hx (hD (φ.f n x) (φ.map_isCocycle hx))

/-- A short exact sequence `0 → A → B → C → 0` of `ℕ`-graded cochain complexes. -/
structure ShortExact {A B C : CochainComplex0.{u}} (i : CochainHom A B) (p : CochainHom B C) :
    Prop where
  /-- `i` is degreewise injective. -/
  inj : ∀ n, Function.Injective (i.f n)
  /-- `p` is degreewise surjective. -/
  surj : ∀ n, Function.Surjective (p.f n)
  /-- `im(i) = ker(p)` in every degree. -/
  exact : ∀ n (b : B.X n), p.f n b = 0 ↔ ∃ a : A.X n, i.f n a = b

/-- **Five-lemma for morphisms of short exact sequences of cochain complexes**: if `α : A → A'`
and `γ : C → C'` are quasi-isomorphisms in a commuting ladder of short exact sequences, then
`β : B → B'` is a quasi-isomorphism. -/
theorem isQuasiIso_of_shortExact {A B C A' B' C' : CochainComplex0.{u}}
    {i : CochainHom A B} {p : CochainHom B C} (hS : ShortExact i p)
    {i' : CochainHom A' B'} {p' : CochainHom B' C'} (hS' : ShortExact i' p')
    {α : CochainHom A A'} {β : CochainHom B B'} {γ : CochainHom C C'}
    (h1 : ∀ n a, β.f n (i.f n a) = i'.f n (α.f n a))
    (h2 : ∀ n b, γ.f n (p.f n b) = p'.f n (β.f n b))
    (hα : α.IsQuasiIso) (hγ : γ.IsQuasiIso) : β.IsQuasiIso := by
  intro n
  constructor
  · -- Injectivity on `H^n`: suppose `d b = 0` and `β b` is a coboundary.
    intro b hb hβb
    have hpc : C.IsCocycle n (p.f n b) := p.map_isCocycle hb
    have hγpb : C'.IsCoboundary n (γ.f n (p.f n b)) := by
      rw [h2]
      exact p'.map_isCoboundary hβb
    have hpb_cob : C.IsCoboundary n (p.f n b) := (hγ n).inj (p.f n b) hpc hγpb
    -- Lift a coboundary witness for `p b` to `B` and subtract to land in `im(i)`.
    have hreduce : ∃ (b₀ : B.X n) (a : A.X n),
        B.IsCoboundary n b₀ ∧ i.f n a = b - b₀ := by
      cases n with
      | zero =>
        rw [CochainComplex0.IsCoboundary] at hpb_cob
        obtain ⟨a, ha⟩ := (hS.exact 0 b).mp hpb_cob
        exact ⟨0, a, rfl, by simpa only [sub_zero] using ha⟩
      | succ k =>
        obtain ⟨c, hc⟩ := hpb_cob
        obtain ⟨u, hu⟩ := hS.surj k c
        have hp_sub : p.f (k + 1) (b - B.d k u) = 0 := by
          rw [map_sub, ← p.comm, hu, hc, sub_self]
        obtain ⟨a, ha⟩ := (hS.exact (k + 1) _).mp hp_sub
        exact ⟨B.d k u, a, ⟨u, rfl⟩, ha⟩
    obtain ⟨b₀, a, hb₀, ha_eq⟩ := hreduce
    have ha_coc : A.IsCocycle n a := by
      apply hS.inj (n + 1)
      rw [map_zero, ← i.comm, ha_eq, map_sub, hb,
        CochainComplex0.isCocycle_of_isCoboundary hb₀, sub_self]
    have hβ_sub : B'.IsCoboundary n (i'.f n (α.f n a)) := by
      rw [← h1, ha_eq, map_sub]
      exact CochainComplex0.isCoboundary_sub hβb (β.map_isCoboundary hb₀)
    -- Now `i' (α a)` is a coboundary in `B'`.
    cases n with
    | zero =>
      rw [CochainComplex0.IsCoboundary] at hβ_sub
      have hαa0 : α.f 0 a = 0 := hS'.inj 0 (by rwa [map_zero])
      have ha0 : a = 0 := (hα 0).inj a ha_coc hαa0
      rw [CochainComplex0.IsCoboundary] at hb₀ ⊢
      have : b - b₀ = 0 := by rw [← ha_eq, ha0, map_zero]
      rw [hb₀, sub_zero] at this
      exact this
    | succ k =>
      obtain ⟨u', hu'⟩ := hβ_sub
      -- `p' u'` is a `k`-cocycle in `C'`; lift its class along `γ : H^k C → H^k C'`.
      have hpu'_coc : C'.IsCocycle k (p'.f k u') := by
        rw [CochainComplex0.IsCocycle, p'.comm, hu']
        exact (hS'.exact (k + 1) _).mpr ⟨α.f (k + 1) a, rfl⟩
      obtain ⟨c, hc_coc, hc_diff⟩ := (hγ k).surj (p'.f k u') hpu'_coc
      obtain ⟨v, hv⟩ := hS.surj k c
      -- `d v` lies in `ker(p) = im(i)` since `p (d v) = d c = 0`.
      have hdv_ker : p.f (k + 1) (B.d k v) = 0 := by
        rw [← p.comm, hv, hc_coc]
      obtain ⟨a₁, ha₁⟩ := (hS.exact (k + 1) _).mp hdv_ker
      -- Adjust `u'` by `β v` and a `B'`-coboundary so that `p' u'' = 0`, hence `u'' = i' w'`.
      have hu''_ex :
          ∃ w' : A'.X k, B'.d k (i'.f k w') = i'.f (k + 1) (α.f (k + 1) (a - a₁)) := by
        cases k with
        | zero =>
          rw [CochainComplex0.IsCoboundary] at hc_diff
          have hp_sub : p'.f 0 (u' - β.f 0 v) = 0 := by
            rw [map_sub, ← h2, hv]
            exact hc_diff
          obtain ⟨w', hw'⟩ := (hS'.exact 0 _).mp hp_sub
          refine ⟨w', ?_⟩
          rw [hw', map_sub, hu', β.comm, ← ha₁, h1, map_sub, map_sub]
        | succ j =>
          obtain ⟨c'₀, hc'₀⟩ := hc_diff
          obtain ⟨t', ht'⟩ := hS'.surj j c'₀
          have hp_sub : p'.f (j + 1) (u' - β.f (j + 1) v - B'.d j t') = 0 := by
            rw [map_sub, map_sub, ← h2, hv, ← p'.comm, ht', hc'₀, sub_self]
          obtain ⟨w', hw'⟩ := (hS'.exact (j + 1) _).mp hp_sub
          refine ⟨w', ?_⟩
          rw [hw', map_sub, map_sub, B'.d_comp_d, sub_zero, hu', β.comm, ← ha₁, h1,
            map_sub, map_sub]
      obtain ⟨w', hw'⟩ := hu''_ex
      have ha₁_coc : A.IsCocycle (k + 1) a₁ := by
        apply hS.inj (k + 2)
        rw [map_zero, ← i.comm, ha₁, B.d_comp_d]
      have hsub_coc : A.IsCocycle (k + 1) (a - a₁) := by
        rw [CochainComplex0.IsCocycle, map_sub, ha_coc, ha₁_coc, sub_self]
      have hα_sub_cob : A'.IsCoboundary (k + 1) (α.f (k + 1) (a - a₁)) := by
        refine ⟨w', hS'.inj (k + 1) ?_⟩
        rw [← i'.comm, hw']
      obtain ⟨w, hw⟩ := (hα (k + 1)).inj (a - a₁) hsub_coc hα_sub_cob
      have hsub_b : B.IsCoboundary (k + 1) (b - b₀) := by
        refine ⟨i.f k w + v, ?_⟩
        rw [map_add, i.comm, hw, map_sub, ha₁, sub_add_cancel, ha_eq]
      have : b = (b - b₀) + b₀ := (sub_add_cancel b b₀).symm
      rw [this]
      exact CochainComplex0.isCoboundary_add hsub_b hb₀
  · -- Surjectivity on `H^n`: given `b' ∈ B'^n` with `d b' = 0`.
    intro b' hb'
    have hpb'_coc : C'.IsCocycle n (p'.f n b') := p'.map_isCocycle hb'
    obtain ⟨c, hc_coc, hc_diff⟩ := (hγ n).surj (p'.f n b') hpb'_coc
    obtain ⟨v, hv⟩ := hS.surj n c
    -- `d v` is in `ker(p) = im(i)` because `p (d v) = d c = 0`.
    have hdv_ker : p.f (n + 1) (B.d n v) = 0 := by
      rw [← p.comm, hv, hc_coc]
    obtain ⟨a₁, ha₁⟩ := (hS.exact (n + 1) _).mp hdv_ker
    have ha₁_coc : A.IsCocycle (n + 1) a₁ := by
      apply hS.inj (n + 2)
      rw [map_zero, ← i.comm, ha₁, B.d_comp_d]
    -- Show `α a₁` is a coboundary in `A'`.
    have hαa₁_cob : A'.IsCoboundary (n + 1) (α.f (n + 1) a₁) := by
      -- Since `p' (b' - β v)` is a coboundary in `C'`, modify `b' - β v` by a coboundary in `B'`
      -- to land in `im(i')`.
      have hland : ∃ (b'₀ : B'.X n) (w' : A'.X n),
          B'.IsCoboundary n b'₀ ∧ i'.f n w' = (b' - β.f n v) - b'₀ := by
        cases n with
        | zero =>
          rw [CochainComplex0.IsCoboundary] at hc_diff
          have hp0 : p'.f 0 (b' - β.f 0 v) = 0 := by
            rw [map_sub, ← h2, hv]
            exact hc_diff
          obtain ⟨w', hw'⟩ := (hS'.exact 0 _).mp hp0
          exact ⟨0, w', rfl, by simpa only [sub_zero] using hw'⟩
        | succ k =>
          obtain ⟨c'₀, hc'₀⟩ := hc_diff
          obtain ⟨t', ht'⟩ := hS'.surj k c'₀
          have hp0 : p'.f (k + 1) ((b' - β.f (k + 1) v) - B'.d k t') = 0 := by
            rw [map_sub, map_sub, ← h2, hv, ← p'.comm, ht', hc'₀, sub_self]
          obtain ⟨w', hw'⟩ := (hS'.exact (k + 1) _).mp hp0
          exact ⟨B'.d k t', w', ⟨t', rfl⟩, hw'⟩
      obtain ⟨b'₀, w', hb'₀, hw'⟩ := hland
      refine ⟨-w', hS'.inj (n + 1) ?_⟩
      rw [map_neg, map_neg, ← i'.comm, hw', map_sub, map_sub, hb',
        CochainComplex0.isCocycle_of_isCoboundary hb'₀, sub_zero, zero_sub, neg_neg,
        β.comm, ← ha₁, h1]
    -- Since `α` is a quasi-isomorphism in degree `n + 1`, `a₁ = d a₂` for some `a₂ ∈ A^n`.
    obtain ⟨a₂, ha₂⟩ := (hα (n + 1)).inj a₁ ha₁_coc hαa₁_cob
    -- Set `b₁ := v - i a₂`; then `d b₁ = 0` and `p b₁ = c`.
    let b₁ : B.X n := v - i.f n a₂
    have hb₁_coc : B.IsCocycle n b₁ := by
      rw [CochainComplex0.IsCocycle]
      dsimp only [b₁]
      rw [map_sub, i.comm, ha₂, ha₁, sub_self]
    -- Now `p' (b' - β b₁) = p' b' - γ c` is a coboundary in `C'`.
    have hp'_diff : C'.IsCoboundary n (p'.f n (b' - β.f n b₁)) := by
      have hp1 : p'.f n (β.f n b₁) = γ.f n c := by
        rw [← h2]
        congr 1
        dsimp only [b₁]
        rw [map_sub, (hS.exact n (i.f n a₂)).mpr ⟨a₂, rfl⟩, sub_zero, hv]
      rw [map_sub, hp1]
      exact hc_diff
    -- Modify `b' - β b₁` by a coboundary `b'₀` to land in `im(i')`, getting `i' w'` a cocycle.
    have hland2 : ∃ (b'₀ : B'.X n) (w' : A'.X n),
        B'.IsCoboundary n b'₀ ∧ i'.f n w' = (b' - β.f n b₁) - b'₀ := by
      cases n with
      | zero =>
        rw [CochainComplex0.IsCoboundary] at hp'_diff
        obtain ⟨w', hw'⟩ := (hS'.exact 0 _).mp hp'_diff
        exact ⟨0, w', rfl, by simpa only [sub_zero] using hw'⟩
      | succ k =>
        obtain ⟨c'₀, hc'₀⟩ := hp'_diff
        obtain ⟨t', ht'⟩ := hS'.surj k c'₀
        have hp0 : p'.f (k + 1) ((b' - β.f (k + 1) b₁) - B'.d k t') = 0 := by
          rw [map_sub, ← p'.comm, ht', hc'₀, sub_self]
        obtain ⟨w', hw'⟩ := (hS'.exact (k + 1) _).mp hp0
        exact ⟨B'.d k t', w', ⟨t', rfl⟩, hw'⟩
    obtain ⟨b'₀, w', hb'₀, hw'⟩ := hland2
    have hw'_coc : A'.IsCocycle n w' := by
      apply hS'.inj (n + 1)
      rw [map_zero, ← i'.comm, hw', map_sub, map_sub, hb', β.map_isCocycle hb₁_coc,
        CochainComplex0.isCocycle_of_isCoboundary hb'₀, sub_self, sub_self]
    obtain ⟨a₃, ha₃_coc, ha₃_diff⟩ := (hα n).surj w' hw'_coc
    refine ⟨b₁ + i.f n a₃, ?_, ?_⟩
    · rw [CochainComplex0.IsCocycle, map_add, hb₁_coc, i.map_isCocycle ha₃_coc, add_zero]
    · have hdecomp : b' - β.f n (b₁ + i.f n a₃) = i'.f n (w' - α.f n a₃) + b'₀ := by
        rw [map_add, h1, map_sub (i'.f n), hw']
        abel
      rw [hdecomp]
      exact CochainComplex0.isCoboundary_add (i'.map_isCoboundary ha₃_diff) hb'₀

end CochainHom

/-! ### 2. First-Quadrant Double Complexes and Total Complex -/

/-- A first-quadrant double complex of abelian groups with commuting horizontal and vertical
differentials. -/
structure DoubleComplex where
  /-- The abelian group in bidegree `(a, b)`. -/
  X : ℕ → ℕ → Type u
  /-- The abelian group structure in bidegree `(a, b)`. -/
  [instAddCommGroup : ∀ a b, AddCommGroup (X a b)]
  /-- Horizontal differential `dH : X^{a, b} → X^{a+1, b}`. -/
  dH : ∀ a b, X a b →+ X (a + 1) b
  /-- Vertical differential `dV : X^{a, b} → X^{a, b+1}`. -/
  dV : ∀ a b, X a b →+ X a (b + 1)
  /-- `dH ∘ dH = 0`. -/
  dH_dH : ∀ a b (x : X a b), dH (a + 1) b (dH a b x) = 0
  /-- `dV ∘ dV = 0`. -/
  dV_dV : ∀ a b (x : X a b), dV a (b + 1) (dV a b x) = 0
  /-- Commuting squares: `dV ∘ dH = dH ∘ dV`. -/
  dV_dH : ∀ a b (x : X a b), dV (a + 1) b (dH a b x) = dH a (b + 1) (dV a b x)

attribute [instance] DoubleComplex.instAddCommGroup

namespace DoubleComplex

/-- The `b`-th horizontal row `(D^{•, b}, dH)` as a cochain complex. -/
abbrev rowComplex (D : DoubleComplex.{u}) (b : ℕ) : CochainComplex0.{u} where
  X a := D.X a b
  d a := D.dH a b
  d_comp_d a x := D.dH_dH a b x

/-- The `a`-th vertical column `(D^{a, •}, dV)` as a cochain complex. -/
abbrev colComplex (D : DoubleComplex.{u}) (a : ℕ) : CochainComplex0.{u} where
  X b := D.X a b
  d b := D.dV a b
  d_comp_d b x := D.dV_dV a b x

/-- Degree-`m` cochains of the total complex `Tot D`: families of elements in `D^{a, b}` for all
`a + b = m`. -/
abbrev TotX (D : DoubleComplex.{u}) (m : ℕ) : Type u :=
  ∀ a b : ℕ, a + b = m → D.X a b

instance instAddCommGroupTotX (D : DoubleComplex.{u}) (m : ℕ) : AddCommGroup (D.TotX m) where
  add x y a b h := x a b h + y a b h
  add_assoc _ _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ add_assoc _ _ _
  zero _ _ _ := 0
  zero_add _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ zero_add _
  add_zero _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ add_zero _
  nsmul n x a b h := n • x a b h
  nsmul_zero _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ succ_nsmul _ _
  neg x a b h := -x a b h
  sub x y a b h := x a b h - y a b h
  sub_eq_add_neg _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _
  zsmul n x a b h := n • x a b h
  zsmul_zero' _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ zero_zsmul _
  zsmul_succ' n _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ neg_add_cancel _
  add_comm _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ add_comm _ _

@[simp] lemma totX_zero_apply (D : DoubleComplex.{u}) (m a b : ℕ) (h : a + b = m) :
    (0 : D.TotX m) a b h = 0 := rfl

@[simp] lemma totX_add_apply (D : DoubleComplex.{u}) {m : ℕ} (x y : D.TotX m)
    (a b : ℕ) (h : a + b = m) : (x + y) a b h = x a b h + y a b h := rfl

@[simp] lemma totX_sub_apply (D : DoubleComplex.{u}) {m : ℕ} (x y : D.TotX m)
    (a b : ℕ) (h : a + b = m) : (x - y) a b h = x a b h - y a b h := rfl

@[simp] lemma totX_neg_apply (D : DoubleComplex.{u}) {m : ℕ} (x : D.TotX m)
    (a b : ℕ) (h : a + b = m) : (-x) a b h = -(x a b h) := rfl

/-- The `(a, b)`-component of the total differential `dTot(x)` (`a + b = m + 1`):
`dH(x_{a-1, b}) + (-1)^a • dV(x_{a, b-1})`. -/
def totDApp (D : DoubleComplex.{u}) (m : ℕ) (x : D.TotX m) (a b : ℕ) (h : a + b = m + 1) :
    D.X a b :=
  (match a, h with
   | 0, _ => 0
   | a' + 1, h => D.dH a' b (x a' b (by omega))) +
  (match b, h with
   | 0, _ => 0
   | b' + 1, h => (-1 : ℤ) ^ a • D.dV a b' (x a b' (by omega)))

@[simp]
lemma totDApp_zero_left (D : DoubleComplex.{u}) (m : ℕ) (x : D.TotX m) (b : ℕ)
    (h : 0 + (b + 1) = m + 1) :
    D.totDApp m x 0 (b + 1) h = D.dV 0 b (x 0 b (by omega)) := by
  simp [totDApp]

@[simp]
lemma totDApp_zero_right (D : DoubleComplex.{u}) (m : ℕ) (x : D.TotX m) (a : ℕ)
    (h : (a + 1) + 0 = m + 1) :
    D.totDApp m x (a + 1) 0 h = D.dH a 0 (x a 0 (by omega)) := by
  simp [totDApp]

@[simp]
lemma totDApp_succ_succ (D : DoubleComplex.{u}) (m : ℕ) (x : D.TotX m) (a b : ℕ)
    (h : (a + 1) + (b + 1) = m + 1) :
    D.totDApp m x (a + 1) (b + 1) h =
      D.dH a (b + 1) (x a (b + 1) (by omega)) +
        (-1 : ℤ) ^ (a + 1) • D.dV (a + 1) b (x (a + 1) b (by omega)) := rfl

/-- The total differential `d^m : Tot^m D →+ Tot^{m+1} D`. -/
def totD (D : DoubleComplex.{u}) (m : ℕ) : D.TotX m →+ D.TotX (m + 1) where
  toFun x a b h := D.totDApp m x a b h
  map_zero' := by
    funext a b h
    cases a <;> cases b <;> simp [totDApp, zsmul_zero]
  map_add' x y := by
    funext a b h
    cases a <;> cases b <;> simp [totDApp, zsmul_add, add_add_add_comm]

lemma totD_comp_totD (D : DoubleComplex.{u}) (m : ℕ) (x : D.TotX m) :
    D.totD (m + 1) (D.totD m x) = 0 := by
  funext a b h
  change D.totDApp (m + 1) (D.totD m x) a b h = 0
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b' =>
      cases b' with
      | zero => omega
      | succ b'' =>
        simp only [totDApp_zero_left]
        change D.dV 0 (b'' + 1) (D.totDApp m x 0 (b'' + 1) (by omega)) = 0
        rw [totDApp_zero_left, D.dV_dV]
  | succ a' =>
    cases b with
    | zero =>
      cases a' with
      | zero => omega
      | succ a'' =>
        simp only [totDApp_zero_right]
        change D.dH (a'' + 1) 0 (D.totDApp m x (a'' + 1) 0 (by omega)) = 0
        rw [totDApp_zero_right, D.dH_dH]
    | succ b' =>
      simp only [totDApp_succ_succ]
      change D.dH a' (b' + 1) (D.totDApp m x a' (b' + 1) (by omega)) +
        (-1 : ℤ) ^ (a' + 1) • D.dV (a' + 1) b' (D.totDApp m x (a' + 1) b' (by omega)) = 0
      cases a' with
      | zero =>
        cases b' with
        | zero =>
          rw [totDApp_zero_left, totDApp_zero_right, D.dV_dH]
          simp
        | succ b'' =>
          rw [totDApp_zero_left, totDApp_succ_succ, map_add, map_zsmul, D.dV_dV, zsmul_zero,
            add_zero, D.dV_dH]
          simp
      | succ a'' =>
        cases b' with
        | zero =>
          rw [totDApp_succ_succ, totDApp_zero_right, map_add, D.dH_dH]
          rw [zero_add (D.dH (a'' + 1) 1 _), map_zsmul, D.dV_dH, ← add_zsmul,
            show (-1 : ℤ) ^ (a'' + 1) + (-1 : ℤ) ^ (a'' + 2) = 0 by ring, zero_zsmul]
        | succ b'' =>
          rw [totDApp_succ_succ, totDApp_succ_succ, map_add, map_add, D.dH_dH,
            zero_add (D.dH (a'' + 1) (b'' + 2) _), map_zsmul, map_zsmul, D.dV_dV, zsmul_zero,
            add_zero, D.dV_dH, ← add_zsmul,
            show (-1 : ℤ) ^ (a'' + 1) + (-1 : ℤ) ^ (a'' + 2) = 0 by ring, zero_zsmul]

/-- The total cochain complex `Tot D` of a first-quadrant double complex `D`. -/
abbrev tot (D : DoubleComplex.{u}) : CochainComplex0.{u} where
  X := D.TotX
  d := D.totD
  d_comp_d := D.totD_comp_totD

/-- Single-bidegree inclusion `D^{a, b} →+ Tot^{a+b} D`. -/
def totSingle (D : DoubleComplex.{u}) (a b : ℕ) : D.X a b →+ D.TotX (a + b) where
  toFun z a' b' h :=
    if ha : a' = a then
      if hb : b' = b then ha ▸ hb ▸ z else 0
    else 0
  map_zero' := by
    funext a' b' h
    change (if ha : a' = a then if hb : b' = b then ha ▸ hb ▸ (0 : D.X a b) else 0 else 0) = 0
    split_ifs with ha hb
    · subst ha hb; rfl
    · rfl
    · rfl
  map_add' z₁ z₂ := by
    funext a' b' h
    rw [totX_add_apply]
    split_ifs with ha hb
    · subst ha hb; rfl
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm

@[simp]
lemma totSingle_apply_self (D : DoubleComplex.{u}) (a b : ℕ) (z : D.X a b) :
    D.totSingle a b z a b rfl = z := by
  simp [totSingle]

lemma totSingle_apply_ne (D : DoubleComplex.{u}) (a b : ℕ) (z : D.X a b)
    {a' b' : ℕ} (h : a' + b' = a + b) (hne : a' ≠ a ∨ b' ≠ b) :
    D.totSingle a b z a' b' h = 0 := by
  dsimp only [totSingle, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with ha hb
  · exfalso; rcases hne with h1 | h2 <;> contradiction
  · rfl
  · rfl

/-! ### 3. Vertical Filtration and Row-Graded Quasi-Isomorphisms -/

/-- The subgroup of degree-`m` total cochains supported in vertical degrees `b ≥ q₀`. -/
def filtSubgroup (D : DoubleComplex.{u}) (q₀ m : ℕ) : AddSubgroup (D.TotX m) where
  carrier := { x | ∀ a b (h : a + b = m), b < q₀ → x a b h = 0 }
  zero_mem' _ _ _ _ := rfl
  add_mem' hx hy a b h hb := by
    rw [totX_add_apply, hx a b h hb, hy a b h hb, add_zero]
  neg_mem' hx a b h hb := by
    rw [totX_neg_apply, hx a b h hb, neg_zero]

/-- Differential on `F^{q₀}(Tot D)`. -/
def filtD (D : DoubleComplex.{u}) (q₀ m : ℕ) :
    D.filtSubgroup q₀ m →+ D.filtSubgroup q₀ (m + 1) where
  toFun x := ⟨D.totD m x.1, fun a b h hb ↦ by
    change D.totDApp m x.1 a b h = 0
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' => rw [totDApp_zero_left, x.2 0 b' (by omega) (by omega), map_zero]
    | succ a' =>
      cases b with
      | zero => rw [totDApp_zero_right, x.2 a' 0 (by omega) (by omega), map_zero]
      | succ b' =>
        rw [totDApp_succ_succ, x.2 a' (b' + 1) (by omega) hb,
          x.2 (a' + 1) b' (by omega) (by omega), map_zero, map_zero, zsmul_zero, add_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The subcomplex `F^{q₀}(Tot D)` of cochains supported in vertical degrees `b ≥ q₀`. -/
abbrev filtSubcomplex (D : DoubleComplex.{u}) (q₀ : ℕ) : CochainComplex0.{u} where
  X m := D.filtSubgroup q₀ m
  d m := D.filtD q₀ m
  d_comp_d m x := Subtype.ext (D.totD_comp_totD m x.1)

private lemma eqRec_zero {D : DoubleComplex.{u}} {a₁ a₂ b : ℕ} (h : a₁ = a₂) :
    (h ▸ (0 : D.X a₁ b)) = 0 := by subst h; rfl

private lemma eqRec_add {D : DoubleComplex.{u}} {a₁ a₂ b : ℕ} (h : a₁ = a₂)
    (x y : D.X a₁ b) : (h ▸ (x + y)) = (h ▸ x) + (h ▸ y) := by subst h; rfl

private lemma eqRec_dH_dH {D : DoubleComplex.{u}} {a₁ a₂ a₃ b : ℕ}
    (h1 : a₁ + 1 = a₂) (h2 : a₂ + 1 = a₃) (x : D.X a₁ b) :
    (h2 ▸ D.dH a₂ b (h1 ▸ D.dH a₁ b x)) = 0 := by
  subst h1; subst h2; exact D.dH_dH a₁ b x

private lemma eqRec_eq_zero_iff {D : DoubleComplex.{u}} {a₁ a₂ b : ℕ}
    (h : a₁ = a₂) (x : D.X a₁ b) : (h ▸ x) = 0 ↔ x = 0 := by subst h; rfl

private lemma eqRec_congr_eq {D : DoubleComplex.{u}} {a₁ a₂ b : ℕ}
    (h : a₁ = a₂) {x y : D.X a₁ b} (hxy : x = y) : (h ▸ x) = (h ▸ y) :=
  congrArg (fun v ↦ h ▸ v) hxy

private lemma eqRec_totX {D : DoubleComplex.{u}} {m a₁ a₂ b : ℕ}
    (h : a₁ = a₂) (x : D.TotX m) (h1 : a₁ + b = m) (h2 : a₂ + b = m) :
    (h ▸ x a₁ b h1) = x a₂ b h2 := by subst h; rfl

/-- Differential on `shiftedRowComplex D q₀`. -/
def shiftedRowD (D : DoubleComplex.{u}) (q₀ m : ℕ) :
    (PLift (q₀ ≤ m) → D.X (m - q₀) q₀) →+
      (PLift (q₀ ≤ m + 1) → D.X (m + 1 - q₀) q₀) where
  toFun f _ :=
    if h : q₀ ≤ m then
      (Nat.sub_add_comm h).symm ▸ D.dH (m - q₀) q₀ (f ⟨h⟩)
    else 0
  map_zero' := by
    funext ⟨h1⟩
    split_ifs with h
    · change (Nat.sub_add_comm h).symm ▸ D.dH (m - q₀) q₀ 0 = 0
      rw [map_zero, eqRec_zero]
    · rfl
  map_add' f g := by
    funext ⟨h1⟩
    split_ifs with h
    · change (Nat.sub_add_comm h).symm ▸ D.dH (m - q₀) q₀ (f ⟨h⟩ + g ⟨h⟩) = _
      rw [map_add, eqRec_add]
      rfl
    · exact (add_zero 0).symm

lemma shiftedRowD_comp_shiftedRowD (D : DoubleComplex.{u}) (q₀ m : ℕ)
    (f : PLift (q₀ ≤ m) → D.X (m - q₀) q₀) :
    D.shiftedRowD q₀ (m + 1) (D.shiftedRowD q₀ m f) = 0 := by
  funext ⟨h2⟩
  dsimp only [shiftedRowD, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases h1 : q₀ ≤ m + 1
  · rw [dite_eq_left h1]
    by_cases h : q₀ ≤ m
    · rw [dite_eq_left h]
      exact eqRec_dH_dH (Nat.sub_add_comm h).symm (Nat.sub_add_comm h1).symm (f ⟨h⟩)
    · rw [dite_eq_right h, map_zero, eqRec_zero]
      rfl
  · rw [dite_eq_right h1]
    rfl

/-- The `q₀`-th row shifted up by `q₀`: degree `m` is `PLift (q₀ ≤ m) → D.X (m - q₀) q₀`,
isomorphic to `D^{m - q₀, q₀}` for `m ≥ q₀` and `0` for `m < q₀`. -/
abbrev shiftedRowComplex (D : DoubleComplex.{u}) (q₀ : ℕ) : CochainComplex0.{u} where
  X m := PLift (q₀ ≤ m) → D.X (m - q₀) q₀
  d m := D.shiftedRowD q₀ m
  d_comp_d m f := D.shiftedRowD_comp_shiftedRowD q₀ m f

/-- Inclusion `F^{q₀ + 1}(Tot D) ⟶ F^{q₀}(Tot D)`. -/
def filtIncl (D : DoubleComplex.{u}) (q₀ : ℕ) :
    CochainHom (D.filtSubcomplex (q₀ + 1)) (D.filtSubcomplex q₀) where
  f _ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun a b h hb ↦ hx a b h (Nat.lt_succ_of_lt hb)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Projection `F^{q₀}(Tot D) ⟶ shiftedRowComplex D q₀` taking the `b = q₀` component. -/
def filtProj (D : DoubleComplex.{u}) (q₀ : ℕ) :
    CochainHom (D.filtSubcomplex q₀) (D.shiftedRowComplex q₀) where
  f m :=
    { toFun := fun x ⟨h⟩ ↦ x.1 (m - q₀) q₀ (Nat.sub_add_cancel h)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  comm m x := by
    funext ⟨h1⟩
    dsimp only [shiftedRowComplex, shiftedRowD, filtSubcomplex, filtD,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases h : q₀ ≤ m
    · rw [dite_eq_left h]
      have htot : D.totD m x.1 ((m - q₀) + 1) q₀ (by omega) =
          D.dH (m - q₀) q₀ (x.1 (m - q₀) q₀ (Nat.sub_add_cancel h)) := by
        change D.totDApp m x.1 ((m - q₀) + 1) q₀ (by omega) = _
        cases q₀ with
        | zero => simp [totDApp]
        | succ q' =>
          rw [totDApp_succ_succ, x.2 ((m - (q' + 1)) + 1) q' (by omega) (Nat.lt_succ_self q'),
            map_zero, zsmul_zero, add_zero]
      rw [← htot]
      exact eqRec_totX (Nat.sub_add_comm h).symm (D.totD m x.1) (by omega) (Nat.sub_add_cancel h1)
    · rw [dite_eq_right h]
      have hsub0 : 0 = m + 1 - q₀ := by omega
      have htot : D.totD m x.1 0 q₀ (by omega) = 0 := by
        change D.totDApp m x.1 0 q₀ (by omega) = 0
        cases q₀ with
        | zero => omega
        | succ q' =>
          rw [totDApp_zero_left, x.2 0 q' (by omega) (Nat.lt_succ_self q'), map_zero]
      rw [← eqRec_totX hsub0 (D.totD m x.1) (by omega) (Nat.sub_add_cancel h1), htot, eqRec_zero]

/-- `0 → F^{q₀+1}(Tot D) → F^{q₀}(Tot D) → shiftedRowComplex D q₀ → 0` is short exact. -/
lemma shortExact_filt (D : DoubleComplex.{u}) (q₀ : ℕ) :
    CochainHom.ShortExact (D.filtIncl q₀) (D.filtProj q₀) where
  inj _ _ _ h := Subtype.ext (congrArg (fun z : (D.filtSubcomplex q₀).X _ ↦ z.1) h)
  surj m y := by
    by_cases h : q₀ ≤ m
    · have hm : (m - q₀) + q₀ = m := Nat.sub_add_cancel h
      refine ⟨⟨fun a b hab ↦ D.totSingle (m - q₀) q₀ (y ⟨h⟩) a b (hab.trans hm.symm),
        fun a b hab hb ↦ D.totSingle_apply_ne (m - q₀) q₀ (y ⟨h⟩) (hab.trans hm.symm)
          (Or.inr (ne_of_lt hb))⟩, ?_⟩
      funext ⟨h'⟩
      dsimp only [filtProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact D.totSingle_apply_self (m - q₀) q₀ (y ⟨h⟩)
    · refine ⟨0, funext fun ⟨h'⟩ ↦ (h h').elim⟩
  exact m x := by
    constructor
    · intro hx
      refine ⟨⟨x.1, fun a b hab hb ↦ ?_⟩, rfl⟩
      by_cases hb' : b < q₀
      · exact x.2 a b hab hb'
      · have hbq : b = q₀ := by omega
        have hm : q₀ ≤ m := by omega
        have ha : a = m - q₀ := by omega
        subst hbq ha
        exact congrFun hx ⟨hm⟩
    · rintro ⟨⟨y, hy⟩, hxy⟩
      have hval : x.1 = y := (congrArg Subtype.val hxy).symm
      funext ⟨hm⟩
      dsimp only [filtProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hval]
      exact hy (m - q₀) q₀ (Nat.sub_add_cancel hm) (Nat.lt_succ_self q₀)

/-- The `q₀`-th row-graded morphism `K.rowComplex q₀ ⟶ L.rowComplex q₀` induced by a
filtration-preserving morphism `φ : Tot K ⟶ Tot L`. -/
def rowGradedHom {K L : DoubleComplex.{u}} (φ : CochainHom K.tot L.tot)
    (hfilt : ∀ (q₀ m : ℕ) (x : K.TotX m),
      (∀ a b h, b < q₀ → x a b h = 0) →
      (∀ a b h, b < q₀ → φ.f m x a b h = 0))
    (q₀ : ℕ) : CochainHom (K.rowComplex q₀) (L.rowComplex q₀) where
  f a :=
    { toFun := fun z ↦ φ.f (a + q₀) (K.totSingle a q₀ z) a q₀ rfl
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]; rfl }
  comm a z := by
    have hcomm := congrFun (congrFun (congrFun (φ.comm (a + q₀) (K.totSingle a q₀ z))
      (a + 1)) q₀) (by omega)
    have hlhs :
        L.tot.d (a + q₀) (φ.f (a + q₀) (K.totSingle a q₀ z)) (a + 1) q₀ (by omega) =
        L.dH a q₀ (φ.f (a + q₀) (K.totSingle a q₀ z) a q₀ rfl) := by
      change L.totDApp (a + q₀) _ (a + 1) q₀ (by omega) = _
      cases q₀ with
      | zero => simp [totDApp]
      | succ q' =>
        rw [totDApp_succ_succ]
        have hz : φ.f (a + (q' + 1)) (K.totSingle a (q' + 1) z) (a + 1) q' (by omega) = 0 :=
          hfilt (q' + 1) (a + (q' + 1)) _
            (fun a' b' hab hb ↦ K.totSingle_apply_ne a (q' + 1) z hab (Or.inr (by omega)))
            (a + 1) q' (by omega) (Nat.lt_succ_self q')
        rw [hz, map_zero, zsmul_zero, add_zero]
    have hsum : (a + 1) + q₀ = a + q₀ + 1 := by omega
    let s1 : K.TotX (a + q₀ + 1) :=
      fun a' b' hab ↦ K.totSingle (a + 1) q₀ (K.dH a q₀ z) a' b' (hab.trans hsum.symm)
    have hdiff : ∀ a' b' (hab : a' + b' = a + q₀ + 1), b' < q₀ + 1 →
        (K.tot.d (a + q₀) (K.totSingle a q₀ z) - s1) a' b' hab = 0 := by
      intro a' b' hab hb'
      change K.totDApp (a + q₀) (K.totSingle a q₀ z) a' b' hab -
        K.totSingle (a + 1) q₀ (K.dH a q₀ z) a' b' (hab.trans hsum.symm) = 0
      cases a' with
      | zero =>
        rw [K.totSingle_apply_ne (a + 1) q₀ _ (hab.trans hsum.symm)
          (Or.inl (Nat.succ_ne_zero a).symm), sub_zero]
        cases b' with
        | zero => omega
        | succ b'' =>
          rw [totDApp_zero_left, K.totSingle_apply_ne a q₀ z (by omega)
            (Or.inr (by omega)), map_zero]
      | succ a'' =>
        cases b' with
        | zero =>
          rw [totDApp_zero_right]
          by_cases hq0 : q₀ = 0
          · subst hq0
            have ha'' : a'' = a := by omega
            subst ha''
            rw [totSingle_apply_self, totSingle_apply_self, sub_self]
          · rw [K.totSingle_apply_ne a q₀ z (by omega) (Or.inr (Ne.symm hq0)), map_zero,
              K.totSingle_apply_ne (a + 1) q₀ _ (hab.trans hsum.symm)
                (Or.inr (Ne.symm hq0)), sub_self]
        | succ b'' =>
          rw [totDApp_succ_succ]
          have hb''_lt : b'' < q₀ := by omega
          rw [K.totSingle_apply_ne a q₀ z (by omega) (Or.inr (ne_of_lt hb''_lt)),
            map_zero, zsmul_zero, add_zero]
          by_cases hbq : b'' + 1 = q₀
          · have ha'' : a'' = a := by omega
            subst ha'' hbq
            rw [totSingle_apply_self, totSingle_apply_self, sub_self]
          · rw [K.totSingle_apply_ne a q₀ z (by omega) (Or.inr hbq), map_zero,
              K.totSingle_apply_ne (a + 1) q₀ _ (hab.trans hsum.symm) (Or.inr hbq), sub_self]
    have hφdiff := hfilt (q₀ + 1) (a + q₀ + 1) _ hdiff (a + 1) q₀ (by omega)
      (Nat.lt_succ_self q₀)
    rw [map_sub] at hφdiff
    have hφeq : φ.f (a + q₀ + 1) (K.tot.d (a + q₀) (K.totSingle a q₀ z)) (a + 1) q₀
        (by omega) = φ.f (a + q₀ + 1) s1 (a + 1) q₀ (by omega) :=
      sub_eq_zero.mp hφdiff
    have hcast : φ.f (a + q₀ + 1) s1 (a + 1) q₀ (by omega) =
        φ.f ((a + 1) + q₀) (K.totSingle (a + 1) q₀ (K.dH a q₀ z)) (a + 1) q₀ rfl := by
      dsimp only [s1]
      have hgen :
          ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (w : K.TotX m₁) (h1 : a + 1 + q₀ = m₁),
            φ.f m₂ (fun a' b' hab ↦ w a' b' (hab.trans hm.symm)) (a + 1) q₀ (h1.trans hm) =
            φ.f m₁ w (a + 1) q₀ h1 := by
        rintro _ _ rfl _ _; rfl
      exact hgen ((a + 1) + q₀) (a + q₀ + 1) hsum (K.totSingle (a + 1) q₀ (K.dH a q₀ z)) rfl
    exact hlhs.symm.trans (hcomm.trans (hφeq.trans hcast))

/-- **Filtered total quasi-isomorphism**: if `K` and `L` vanish in vertical degrees `b ≥ N`,
and `φ : Tot K ⟶ Tot L` preserves the decreasing vertical filtration `F^{q₀}` and induces a
quasi-isomorphism on every row `rowGradedHom φ hfilt q₀` (`q₀ < N`), then `φ` is a
quasi-isomorphism `Tot K ⟶ Tot L`. -/
theorem isQuasiIso_of_rowGraded_isQuasiIso {K L : DoubleComplex.{u}} {N : ℕ}
    (hKN : ∀ a b, N ≤ b → Subsingleton (K.X a b))
    (hLN : ∀ a b, N ≤ b → Subsingleton (L.X a b))
    (φ : CochainHom K.tot L.tot)
    (hfilt : ∀ (q₀ m : ℕ) (x : K.TotX m),
      (∀ a b h, b < q₀ → x a b h = 0) →
      (∀ a b h, b < q₀ → φ.f m x a b h = 0))
    (hgr : ∀ (q₀ : ℕ), q₀ < N → (rowGradedHom φ hfilt q₀).IsQuasiIso) :
    φ.IsQuasiIso := by
  -- Restrict `φ` to `F^{q₀}(Tot K) ⟶ F^{q₀}(Tot L)`.
  let φF (q₀ : ℕ) : CochainHom (K.filtSubcomplex q₀) (L.filtSubcomplex q₀) :=
    { f := fun m ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨φ.f m x, hfilt q₀ m x hx⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      comm := fun m x ↦ Subtype.ext (φ.comm m x.1) }
  -- Induct `q₀` downward from `N` to `0`.
  have hdown : ∀ k : ℕ, k ≤ N → (φF (N - k)).IsQuasiIso := by
    intro k
    induction k with
    | zero =>
      intro _ n
      simp only [Nat.sub_zero]
      have hsubK : ∀ m, Subsingleton ((K.filtSubcomplex N).X m) := fun m ↦
        ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <|
          funext fun a ↦ funext fun b ↦ funext fun hab ↦ by
            dsimp only
            by_cases hb : b < N
            · rw [hx a b hab hb, hy a b hab hb]
            · exact (hKN a b (Nat.le_of_not_lt hb)).elim _ _⟩
      have hsubL : ∀ m, Subsingleton ((L.filtSubcomplex N).X m) := fun m ↦
        ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <|
          funext fun a ↦ funext fun b ↦ funext fun hab ↦ by
            dsimp only
            by_cases hb : b < N
            · rw [hx a b hab hb, hy a b hab hb]
            · exact (hLN a b (Nat.le_of_not_lt hb)).elim _ _⟩
      exact ⟨fun x _ _ ↦ by
        rw [(hsubK n).elim x 0]; exact CochainComplex0.isCoboundary_zero _ n,
        fun y _ ↦ ⟨0, by rw [CochainComplex0.IsCocycle, map_zero], by
          rw [(hsubL n).elim (y - _) 0]; exact CochainComplex0.isCoboundary_zero _ n⟩⟩
    | succ k ih =>
      intro hk
      set q₀ := N - (k + 1)
      have hq₀_lt : q₀ < N := by omega
      have hq₀_succ : q₀ + 1 = N - k := by omega
      have hα : (φF (q₀ + 1)).IsQuasiIso := hq₀_succ ▸ ih (by omega)
      let rowHom := rowGradedHom φ hfilt q₀
      let γ : CochainHom (K.shiftedRowComplex q₀) (L.shiftedRowComplex q₀) :=
        { f := fun m ↦
            { toFun := fun f ⟨hm⟩ ↦ rowHom.f (m - q₀) (f ⟨hm⟩)
              map_zero' := funext fun _ ↦ map_zero _
              map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
          comm := fun m f ↦ by
            funext ⟨hm1⟩
            dsimp only [shiftedRowComplex, shiftedRowD, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            by_cases hm : q₀ ≤ m
            · rw [dite_eq_left hm, dite_eq_left hm]
              have htrans : ∀ {a₁ a₂ : ℕ} (e : a₁ = a₂) (v : K.X a₁ q₀),
                  (e ▸ rowHom.f a₁ v) = rowHom.f a₂ (e ▸ v) := by rintro _ _ rfl _; rfl
              rw [← htrans (Nat.sub_add_comm hm).symm]
              exact eqRec_congr_eq (Nat.sub_add_comm hm).symm (rowHom.comm (m - q₀) (f ⟨hm⟩))
            · rw [dite_eq_right hm, dite_eq_right hm, map_zero] }
      have hγ : γ.IsQuasiIso := by
        intro m
        by_cases hm : q₀ ≤ m
        · have hrow := hgr q₀ hq₀_lt (m - q₀)
          constructor
          · intro x hx hγx
            have hx₀ : (K.rowComplex q₀).IsCocycle (m - q₀) (x ⟨hm⟩) := by
              have h1 := congrFun hx ⟨Nat.le_succ_of_le hm⟩
              dsimp only [shiftedRowComplex, shiftedRowD,
                AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
              rw [dite_eq_left hm, Pi.zero_apply, eqRec_eq_zero_iff] at h1
              exact h1
            have hγx₀ : (L.rowComplex q₀).IsCoboundary (m - q₀)
                (rowHom.f (m - q₀) (x ⟨hm⟩)) := by
              by_cases hmq : m = q₀
              · subst hmq
                have hzero_gen : ∀ m' : ℕ, m' = q₀ →
                    ∀ w : (L.shiftedRowComplex q₀).X m',
                      (L.shiftedRowComplex q₀).IsCoboundary m' w → w = 0 := by
                  intro m' hm' w hw
                  cases m' with
                  | zero => exact hw
                  | succ k' =>
                    obtain ⟨u, hu⟩ := hw
                    rw [← hu]
                    funext ⟨h'⟩
                    dsimp only [shiftedRowComplex, shiftedRowD,
                      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
                    rw [dite_eq_right (by omega : ¬q₀ ≤ k')]
                    rfl
                have hzero : γ.f q₀ x = 0 := hzero_gen q₀ rfl (γ.f q₀ x) hγx
                have h0 := congrFun hzero ⟨le_rfl⟩
                change rowHom.f (q₀ - q₀) (x ⟨le_rfl⟩) = 0 at h0
                have hsub : q₀ - q₀ = 0 := Nat.sub_self q₀
                have htrans : ∀ (c : ℕ) (hc : c = 0) (v : L.X c q₀),
                    v = 0 → (L.rowComplex q₀).IsCoboundary c v := by
                  rintro _ rfl _ hv; exact hv
                exact htrans (q₀ - q₀) hsub _ h0
              · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                subst hm'
                have hq_le_m' : q₀ ≤ m' := by omega
                obtain ⟨u, hu⟩ := hγx
                have hu' := congrFun hu ⟨hm⟩
                dsimp only [shiftedRowComplex, shiftedRowD, γ,
                  AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hu'
                rw [dite_eq_left hq_le_m'] at hu'
                have htrans : ∀ (c : ℕ) (e : (m' - q₀) + 1 = c) (w : L.X c q₀),
                    (e ▸ L.dH (m' - q₀) q₀ (u ⟨hq_le_m'⟩)) = w →
                    (L.rowComplex q₀).IsCoboundary c w := by
                  rintro _ rfl _ hw; exact ⟨u ⟨hq_le_m'⟩, hw⟩
                exact htrans (m' + 1 - q₀) (Nat.sub_add_comm hq_le_m').symm _ hu'
            have hx₀_cob := hrow.inj (x ⟨hm⟩) hx₀ hγx₀
            by_cases hmq : m = q₀
            · subst hmq
              have hsub : q₀ - q₀ = 0 := Nat.sub_self q₀
              have hx0 : x ⟨le_rfl⟩ = 0 := by
                have htrans : ∀ (c : ℕ) (hc : c = 0) (v : K.X c q₀),
                    (K.rowComplex q₀).IsCoboundary c v → v = 0 := by
                  rintro _ rfl _ hv; exact hv
                exact htrans (q₀ - q₀) hsub _ hx₀_cob
              have hxe : x = 0 := funext fun ⟨_⟩ ↦ hx0
              rw [hxe]
              exact CochainComplex0.isCoboundary_zero _ _
            · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
              subst hm'
              have hq_le_m' : q₀ ≤ m' := by omega
              have htrans : ∀ (c : ℕ) (e : (m' - q₀) + 1 = c) (w : K.X c q₀),
                  (K.rowComplex q₀).IsCoboundary c w →
                  ∃ u₀ : K.X (m' - q₀) q₀, (e ▸ K.dH (m' - q₀) q₀ u₀) = w := by
                rintro _ rfl _ ⟨u₀, hu₀⟩; exact ⟨u₀, hu₀⟩
              obtain ⟨u₀, hu₀⟩ :=
                htrans (m' + 1 - q₀) (Nat.sub_add_comm hq_le_m').symm _ hx₀_cob
              refine ⟨fun _ ↦ u₀, funext fun ⟨_⟩ ↦ ?_⟩
              dsimp only [shiftedRowComplex, shiftedRowD, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              rw [dite_eq_left hq_le_m']
              exact hu₀
          · intro y hy
            have hy₀ : (L.rowComplex q₀).IsCocycle (m - q₀) (y ⟨hm⟩) := by
              have h1 := congrFun hy ⟨Nat.le_succ_of_le hm⟩
              dsimp only [shiftedRowComplex, shiftedRowD,
                AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
              rw [dite_eq_left hm, Pi.zero_apply, eqRec_eq_zero_iff] at h1
              exact h1
            obtain ⟨x₀, hx₀_coc, hx₀_diff⟩ := hrow.surj (y ⟨hm⟩) hy₀
            refine ⟨fun _ ↦ x₀, ?_, ?_⟩
            · funext ⟨hm1⟩
              dsimp only [shiftedRowComplex, shiftedRowD, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              rw [dite_eq_left hm, Pi.zero_apply, eqRec_eq_zero_iff]
              exact hx₀_coc
            · by_cases hmq : m = q₀
              · subst hmq
                have hsub : q₀ - q₀ = 0 := Nat.sub_self q₀
                have hdiff0 : y ⟨le_rfl⟩ - rowHom.f (q₀ - q₀) x₀ = 0 := by
                  have htrans : ∀ (c : ℕ) (hc : c = 0) (v : L.X c q₀),
                      (L.rowComplex q₀).IsCoboundary c v → v = 0 := by
                    rintro _ rfl _ hv; exact hv
                  exact htrans (q₀ - q₀) hsub _ hx₀_diff
                have hye : y - γ.f q₀ (fun _ ↦ x₀) = 0 := funext fun ⟨_⟩ ↦ hdiff0
                rw [hye]
                exact CochainComplex0.isCoboundary_zero _ _
              · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                subst hm'
                have hq_le_m' : q₀ ≤ m' := by omega
                have htrans : ∀ (c : ℕ) (e : (m' - q₀) + 1 = c) (w : L.X c q₀),
                    (L.rowComplex q₀).IsCoboundary c w →
                    ∃ u₀ : L.X (m' - q₀) q₀, (e ▸ L.dH (m' - q₀) q₀ u₀) = w := by
                  rintro _ rfl _ ⟨u₀, hu₀⟩; exact ⟨u₀, hu₀⟩
                obtain ⟨u₀, hu₀⟩ :=
                  htrans (m' + 1 - q₀) (Nat.sub_add_comm hq_le_m').symm _ hx₀_diff
                refine ⟨fun _ ↦ u₀, funext fun ⟨_⟩ ↦ ?_⟩
                dsimp only [shiftedRowComplex, shiftedRowD, γ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
                rw [dite_eq_left hq_le_m']
                exact hu₀
        · -- `m < q₀`: `PLift (q₀ ≤ m)` is empty, so both degree-`m` groups vanish.
          have hsubK : Subsingleton ((K.shiftedRowComplex q₀).X m) :=
            ⟨fun f g ↦ funext fun ⟨h'⟩ ↦ (hm h').elim⟩
          have hsubL : Subsingleton ((L.shiftedRowComplex q₀).X m) :=
            ⟨fun f g ↦ funext fun ⟨h'⟩ ↦ (hm h').elim⟩
          exact ⟨fun x _ _ ↦ by
            rw [hsubK.elim x 0]; exact CochainComplex0.isCoboundary_zero _ m,
            fun y _ ↦ ⟨0, by rw [CochainComplex0.IsCocycle, map_zero], by
              rw [hsubL.elim (y - _) 0]; exact CochainComplex0.isCoboundary_zero _ m⟩⟩
      -- Verify commutation of the filtration ladder and apply the five-lemma.
      refine CochainHom.isQuasiIso_of_shortExact (K.shortExact_filt q₀) (L.shortExact_filt q₀)
        (fun _ _ ↦ rfl) (fun m x ↦ ?_) hα hγ
      funext ⟨hm⟩
      dsimp only [γ, filtProj, φF, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hsub : m - q₀ + q₀ = m := Nat.sub_add_cancel hm
      let s : K.TotX m := fun a b hab ↦
        K.totSingle (m - q₀) q₀ (x.1 (m - q₀) q₀ hsub) a b (hab.trans hsub.symm)
      have hdiff_filt : ∀ a b (hab : a + b = m), b < q₀ + 1 → (x.1 - s) a b hab = 0 := by
        intro a b hab hb
        change x.1 a b hab - s a b hab = 0
        by_cases hb' : b < q₀
        · dsimp only [s]
          rw [x.2 a b hab hb', K.totSingle_apply_ne (m - q₀) q₀ _ (hab.trans hsub.symm)
            (Or.inr (ne_of_lt hb')), sub_zero]
        · have hbq : b = q₀ := by omega
          have ha : a = m - q₀ := by omega
          subst hbq ha
          dsimp only [s]
          rw [totSingle_apply_self, sub_self]
      have hφdiff := hfilt (q₀ + 1) m (x.1 - s) hdiff_filt (m - q₀) q₀ hsub
        (Nat.lt_succ_self q₀)
      rw [map_sub] at hφdiff
      have heq_entry : φ.f m s (m - q₀) q₀ hsub = φ.f m x.1 (m - q₀) q₀ hsub :=
        (sub_eq_zero.mp hφdiff).symm
      have hs_eq :
          rowHom.f (m - q₀) (x.1 (m - q₀) q₀ hsub) = φ.f m s (m - q₀) q₀ hsub := by
        dsimp only [rowHom, rowGradedHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, s]
        have hgen :
            ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (w : K.TotX m₁) (h1 : m - q₀ + q₀ = m₁),
              φ.f m₁ w (m - q₀) q₀ h1 =
              φ.f m₂ (fun a b hab ↦ w a b (hab.trans he.symm)) (m - q₀) q₀
                (h1.trans he) := by
          rintro _ _ rfl _ _; rfl
        exact hgen (m - q₀ + q₀) m hsub
          (K.totSingle (m - q₀) q₀ (x.1 (m - q₀) q₀ hsub)) rfl
      exact hs_eq.trans heq_entry
  -- Finally identify `F^0(Tot)` with `Tot`.
  have h0 : (φF 0).IsQuasiIso := (Nat.sub_self N) ▸ hdown N le_rfl
  intro m
  constructor
  · intro x hx hφx
    have hx' : (K.filtSubcomplex 0).IsCocycle m
        ⟨x, fun _ _ _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩ :=
      Subtype.ext hx
    have hφx' : (L.filtSubcomplex 0).IsCoboundary m
        ((φF 0).f m ⟨x, fun _ _ _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩) := by
      cases m with
      | zero => exact Subtype.ext hφx
      | succ k =>
        obtain ⟨u, hu⟩ := hφx
        exact ⟨⟨u, fun _ _ _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩, Subtype.ext hu⟩
    have hc := (h0 m).inj _ hx' hφx'
    cases m with
    | zero => exact congrArg Subtype.val hc
    | succ k =>
      obtain ⟨u, hu⟩ := hc
      exact ⟨u.1, congrArg Subtype.val hu⟩
  · intro y hy
    have hy' : (L.filtSubcomplex 0).IsCocycle m
        ⟨y, fun _ _ _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩ :=
      Subtype.ext hy
    obtain ⟨x, hx_coc, hx_diff⟩ := (h0 m).surj _ hy'
    refine ⟨x.1, congrArg Subtype.val hx_coc, ?_⟩
    cases m with
    | zero => exact congrArg Subtype.val hx_diff
    | succ k =>
      obtain ⟨u, hu⟩ := hx_diff
      exact ⟨u.1, congrArg Subtype.val hu⟩

/-! ### 4. Column Acyclicity to Total Acyclicity and Zero-Horizontal Splitting -/

/-- **Column acyclicity implies total acyclicity**: if for a fixed total degree `m`, every column
`D.colComplex a` is acyclic at `b` whenever `a + b = m`, then `D.tot` is acyclic at `m`. -/
theorem acyclicAt_tot_of_columns (D : DoubleComplex.{u}) (m : ℕ)
    (hcol : ∀ a b, a + b = m → (D.colComplex a).AcyclicAt b) :
    D.tot.AcyclicAt m := by
  cases m with
  | zero =>
    intro x hx
    funext a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    have hcoc : (D.colComplex 0).IsCocycle 0 (x 0 0 rfl) := by
      have h01 := congrFun (congrFun (congrFun hx 0) 1) rfl
      change D.totDApp 0 x 0 1 rfl = 0 at h01
      rw [totDApp_zero_left] at h01
      exact h01
    exact hcol 0 0 rfl (x 0 0 rfl) hcoc
  | succ n =>
    intro x hx
    -- Construct `y(a, n - a)` inductively for `0 ≤ a ≤ n` so `(dTot y)_{a, n+1-a} = x_{a, n+1-a}`.
    have hbuild : ∀ (k : ℕ) (hk : k ≤ n),
        ∃ (f : ∀ a : ℕ, a ≤ k → D.X a (n - a)),
          (∀ (a : ℕ) (ha : a ≤ k),
            (match a, ha with
             | 0, _ => 0
             | a' + 1, ha =>
               D.dH a' (n - (a' + 1) + 1)
                 ((by omega : n - a' = n - (a' + 1) + 1) ▸ f a' (by omega))) +
              (-1 : ℤ) ^ a • D.dV a (n - a) (f a ha) =
              x a (n - a + 1) (by omega)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hcoc : (D.colComplex 0).IsCocycle (n + 1) (x 0 (n + 1) (by omega)) := by
          have h0 := congrFun (congrFun (congrFun hx 0) (n + 2)) (by omega)
          change D.totDApp (n + 1) x 0 (n + 2) (by omega) = 0 at h0
          rw [totDApp_zero_left] at h0
          exact h0
        obtain ⟨u, hu⟩ := hcol 0 (n + 1) (by omega) _ hcoc
        refine ⟨fun a ha ↦ (by omega : 0 = a) ▸ (by omega : n = n - a) ▸ u,
          fun a ha ↦ ?_⟩
        have ha0 : a = 0 := by omega
        subst ha0
        simpa [colComplex] using hu
      | succ k ih =>
        intro hk
        obtain ⟨f, hf⟩ := ih (by omega)
        let b : ℕ := n - (k + 1)
        have hb1 : n - k = b + 1 := by omega
        let z : D.X (k + 1) (b + 1) :=
          x (k + 1) (b + 1) (by omega) - D.dH k (b + 1) (hb1 ▸ f k le_rfl)
        have hz_coc : (D.colComplex (k + 1)).IsCocycle (b + 1) z := by
          change D.dV (k + 1) (b + 1) z = 0
          dsimp only [z]
          rw [map_sub, D.dV_dH]
          have hinv := hf k le_rfl
          have hdH_inv : D.dH k (n - k + 1) (x k (n - k + 1) (by omega)) =
              (-1 : ℤ) ^ k • D.dH k (n - k + 1) (D.dV k (n - k) (f k le_rfl)) := by
            rw [← hinv, map_add, map_zsmul]
            cases k with
            | zero => simp
            | succ k' =>
              rw [D.dH_dH, zero_add]
          have htot_x := congrFun (congrFun (congrFun hx (k + 1)) (b + 2)) (by omega)
          change D.totDApp (n + 1) x (k + 1) (b + 2) (by omega) = 0 at htot_x
          rw [totDApp_succ_succ] at htot_x
          have hmul : (-1 : ℤ) ^ (k + 1) • D.dV (k + 1) (b + 1) (x (k + 1) (b + 1) (by omega)) =
              -D.dH k (b + 2) (x k (b + 2) (by omega)) := eq_neg_of_add_eq_zero_right htot_x
          have hmul2 : D.dV (k + 1) (b + 1) (x (k + 1) (b + 1) (by omega)) =
              (-1 : ℤ) ^ k • D.dH k (b + 2) (x k (b + 2) (by omega)) := by
            have := congrArg (fun w ↦ (-1 : ℤ) ^ (k + 1) • w) hmul
            rw [← mul_zsmul, ← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega,
              pow_mul, neg_one_sq, one_pow, one_zsmul, zsmul_neg, ← neg_zsmul,
              show -((-1 : ℤ) ^ (k + 1)) = (-1 : ℤ) ^ k by rw [pow_succ]; ring] at this
            exact this
          rw [hmul2]
          have htrans : ∀ (c : ℕ) (hc : c = b + 1) (v : D.X k c) (h1 : k + (c + 1) = n + 1),
              D.dH k (c + 1) (x k (c + 1) h1) = (-1 : ℤ) ^ k • D.dH k (c + 1) (D.dV k c v) →
              (-1 : ℤ) ^ k • D.dH k (b + 2) (x k (b + 2) (by omega)) -
                D.dH k (b + 1 + 1) (D.dV k (b + 1) (hc ▸ v)) = 0 := by
            rintro _ rfl v _ h
            rw [h, ← mul_zsmul, ← pow_add, show k + k = 2 * k by omega, pow_mul, neg_one_sq,
              one_pow, one_zsmul, sub_self]
          exact htrans (n - k) hb1 (f k le_rfl) (by omega) hdH_inv
        obtain ⟨u, hu⟩ := hcol (k + 1) (b + 1) (by omega) z hz_coc
        let y_new : D.X (k + 1) b := (-1 : ℤ) ^ (k + 1) • u
        refine ⟨fun a ha ↦ if hle : a ≤ k then f a hle else (by
            have : a = k + 1 := by omega
            subst this
            exact y_new), fun a ha ↦ ?_⟩
        by_cases hle : a ≤ k
        · simp only [dite_eq_left hle]
          cases a with
          | zero => simpa using hf 0 (Nat.zero_le k)
          | succ a' =>
            have hle' : a' ≤ k := by omega
            simpa [dite_eq_left hle'] using hf (a' + 1) hle
        · have ha_eq : a = k + 1 := by omega
          subst ha_eq
          simp only [dite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self k)), dite_eq_left le_rfl]
          dsimp only [y_new]
          rw [map_zsmul, ← mul_zsmul, ← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega,
            pow_mul, neg_one_sq, one_pow, one_zsmul]
          change _ + D.dV (k + 1) b u = _
          have hu' : D.dV (k + 1) b u = z := hu
          rw [hu']
          dsimp only [z]
          exact add_sub_cancel _ _
    obtain ⟨f, hf⟩ := hbuild n le_rfl
    let y : D.TotX n := fun a b hab ↦
      (by omega : n - a = b) ▸ f a (by omega)
    refine ⟨y, funext fun a ↦ funext fun b ↦ funext fun hab ↦ ?_⟩
    change D.totDApp n y a b hab = x a b hab
    cases b with
    | zero =>
      have ha : a = n + 1 := by omega
      subst ha
      rw [totDApp_zero_right]
      -- Show `z := x (n+1) 0 - dH n 0 (y n 0)` is a `0`-cocycle in column `n+1`, hence `0`.
      let z : D.X (n + 1) 0 := x (n + 1) 0 (by omega) - D.dH n 0 (y n 0 (by omega))
      have hz_coc : (D.colComplex (n + 1)).IsCocycle 0 z := by
        change D.dV (n + 1) 0 z = 0
        dsimp only [z]
        rw [map_sub, D.dV_dH]
        have hinv := hf n le_rfl
        have hsub0 : n - n = 0 := Nat.sub_self n
        have hdH_inv : D.dH n 1 (x n 1 (by omega)) =
            (-1 : ℤ) ^ n • D.dH n 1 (D.dV n 0 (y n 0 (by omega))) := by
          dsimp only [y]
          have hdH_eq : D.dH n (n - n + 1) (x n (n - n + 1) (by omega)) =
              (-1 : ℤ) ^ n • D.dH n (n - n + 1) (D.dV n (n - n) (f n le_rfl)) := by
            rw [← hinv, map_add, map_zsmul]
            cases n with
            | zero => simp
            | succ n' => rw [D.dH_dH, zero_add]
          have htrans : ∀ (c : ℕ) (hc : c = 0) (v : D.X n c) (h1 : n + (c + 1) = n + 1),
              D.dH n (c + 1) (x n (c + 1) h1) = (-1 : ℤ) ^ n • D.dH n (c + 1) (D.dV n c v) →
              D.dH n 1 (x n 1 (by omega)) = (-1 : ℤ) ^ n • D.dH n 1 (D.dV n 0 (hc ▸ v)) := by
            rintro _ rfl v _ h; exact h
          exact htrans (n - n) hsub0 (f n le_rfl) (by omega) hdH_eq
        have htot_x := congrFun (congrFun (congrFun hx (n + 1)) 1) (by omega)
        change D.totDApp (n + 1) x (n + 1) 1 (by omega) = 0 at htot_x
        rw [totDApp_succ_succ] at htot_x
        have hmul : (-1 : ℤ) ^ (n + 1) • D.dV (n + 1) 0 (x (n + 1) 0 (by omega)) =
            -D.dH n 1 (x n 1 (by omega)) := eq_neg_of_add_eq_zero_right htot_x
        have hmul2 : D.dV (n + 1) 0 (x (n + 1) 0 (by omega)) =
            (-1 : ℤ) ^ n • D.dH n 1 (x n 1 (by omega)) := by
          have := congrArg (fun w ↦ (-1 : ℤ) ^ (n + 1) • w) hmul
          rw [← mul_zsmul, ← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega,
            pow_mul, neg_one_sq, one_pow, one_zsmul, zsmul_neg, ← neg_zsmul,
            show -((-1 : ℤ) ^ (n + 1)) = (-1 : ℤ) ^ n by rw [pow_succ]; ring] at this
          exact this
        rw [hmul2, hdH_inv, ← mul_zsmul, ← pow_add, show n + n = 2 * n by omega, pow_mul,
          neg_one_sq, one_pow, one_zsmul, sub_self]
      have hz0 : z = 0 := hcol (n + 1) 0 (by omega) z hz_coc
      exact (sub_eq_zero.mp hz0).symm
    | succ b' =>
      have ha_le : a ≤ n := by omega
      have hb'_eq : n - a = b' := by omega
      subst hb'_eq
      have hinv := hf a ha_le
      cases a with
      | zero =>
        rw [totDApp_zero_left]
        dsimp only [y]
        simpa using hinv
      | succ a' =>
        rw [totDApp_succ_succ]
        dsimp only [y]
        exact hinv

/-- **Zero-horizontal splitting**: if a double complex `D` has zero horizontal differentials
(`D.dH = 0`) and `D.tot` is acyclic at `a + b`, then the `a`-th column `D.colComplex a` is
acyclic at `b`. -/
theorem acyclicAt_col_of_dH_zero (D : DoubleComplex.{u})
    (hdH : ∀ a b (x : D.X a b), D.dH a b x = 0)
    (a b : ℕ) (htot : D.tot.AcyclicAt (a + b)) :
    (D.colComplex a).AcyclicAt b := by
  intro z hz
  have hcoc : D.tot.IsCocycle (a + b) (D.totSingle a b z) := by
    funext a' b' hab
    change D.totDApp (a + b) (D.totSingle a b z) a' b' hab = 0
    cases a' with
    | zero =>
      cases b' with
      | zero => omega
      | succ b'' =>
        rw [totDApp_zero_left]
        by_cases h0 : a = 0 ∧ b'' = b
        · rcases h0 with ⟨rfl, rfl⟩
          rw [totSingle_apply_self]
          exact hz
        · rw [D.totSingle_apply_ne a b z (by omega) (by tauto), map_zero]
    | succ a'' =>
      cases b' with
      | zero => rw [totDApp_zero_right, hdH]
      | succ b'' =>
        rw [totDApp_succ_succ, hdH, zero_add]
        by_cases h0 : a'' + 1 = a ∧ b'' = b
        · rcases h0 with ⟨ha, rfl⟩
          subst ha
          rw [totSingle_apply_self]
          change (-1 : ℤ) ^ (a'' + 1) • (D.colComplex (a'' + 1)).d b'' z = 0
          rw [hz, zsmul_zero]
        · rw [D.totSingle_apply_ne a b z (by omega) (by tauto), map_zero, zsmul_zero]
  have hcob := htot (D.totSingle a b z) hcoc
  cases b with
  | zero =>
    cases a with
    | zero =>
      have := congrFun (congrFun (congrFun hcob 0) 0) rfl
      rw [totSingle_apply_self, totX_zero_apply] at this
      exact this
    | succ a' =>
      obtain ⟨y, hy⟩ := hcob
      have hcomp := congrFun (congrFun (congrFun hy (a' + 1)) 0) rfl
      change D.totDApp a' y (a' + 1) 0 rfl = D.totSingle (a' + 1) 0 z (a' + 1) 0 rfl at hcomp
      rw [totDApp_zero_right, hdH, totSingle_apply_self] at hcomp
      exact hcomp.symm
  | succ b' =>
    obtain ⟨y, hy⟩ := hcob
    have hcomp := congrFun (congrFun (congrFun hy a) (b' + 1)) rfl
    change D.totDApp (a + b') y a (b' + 1) rfl = D.totSingle a (b' + 1) z a (b' + 1) rfl at hcomp
    rw [totSingle_apply_self] at hcomp
    refine ⟨(-1 : ℤ) ^ a • y a b' rfl, ?_⟩
    change D.dV a b' ((-1 : ℤ) ^ a • y a b' rfl) = z
    rw [map_zsmul]
    cases a with
    | zero =>
      rw [totDApp_zero_left] at hcomp
      simpa using hcomp
    | succ a' =>
      rw [totDApp_succ_succ, hdH, zero_add] at hcomp
      exact hcomp

end DoubleComplex

end AlgebraicGeometry.NoriConnectivityLefschetz
