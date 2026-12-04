module

public import Mathlib.Topology.Subpath
public import TauCeti.CategoryTheory.Codiscrete
public import TauCeti.Topology.Circle.Degree

/-!
# Thin Loops, Thin Equivalence, and the Thin Fundamental Groupoid

This module develops the theory of thin loops, thin equivalence of continuous paths
(Barrett 1991, Caetano--Picken 1994), and the thin fundamental groupoid of a topological space,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

A loop `γ : Path a a` in a topological space `X` is **thin** (`PaperLib.Path.IsThinLoop`) if it is
null-homotopic relative to its endpoints via a homotopy whose image stays inside `Set.range γ`.
Two paths `γ₀ γ₁ : Path a b` with common endpoints are **thinly equivalent**
(`PaperLib.Path.ThinEquiv`) if they can be joined by a finite chain of paths in `Path a b` whose
consecutive back-and-forth loops `(β j.castSucc).trans (β j.succ).symm` are thin. Taking the
transitive closure yields a genuine equivalence relation (`PaperLib.Path.thinEquivSetoid`) without
concatenating homotopies of incomparable 1-dimensional images.

On `ℝ`, connectedness of path images implies convexity, so every loop in `ℝ` (and hence in
`unitInterval` via retraction `Set.projIcc`) is thin, and any two paths with common endpoints in
`ℝ` or `unitInterval` are thinly equivalent. Pushing forward along a path `γ : Path a b` yields
thin invariance under continuous endpoint-preserving reparametrizations, unit laws, subpath
concatenation, and associativity. Combining these with 1-step whiskering makes the quotient
`PaperLib.ThinFundamentalGroupoid X` a `CategoryTheory.Groupoid` equipped with a canonical full
projection functor `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid` onto
`FundamentalGroupoid X`. On `ℝ`, both groupoids are canonically equivalent to
`CategoryTheory.Codiscrete ℝ`, whereas on `Circle` winding-number obstruction separates
`Circle.expLoop` from `Path.refl 1` up to `PaperLib.Path.ThinEquiv`.

## Main definitions

- `PaperLib.Path.IsThinLoop`, `PaperLib.Path.ThinEquiv`, `PaperLib.Path.thinEquivSetoid`:
  thin null-homotopic loops, finite-chain thin equivalence of paths, and its setoid.
- `PaperLib.ThinFundamentalGroupoid`, `PaperLib.ThinFundamentalGroupoid.equiv`,
  `PaperLib.ThinFundamentalGroupoid.instGroupoid`: the thin fundamental groupoid and its
  `CategoryTheory.Groupoid` structure.
- `PaperLib.ThinFundamentalGroupoid.map`, `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid`:
  functorial pushforward along continuous maps and canonical projection to `FundamentalGroupoid X`.
- `PaperLib.ThinFundamentalGroupoid.realEquivCodiscrete`,
  `PaperLib.FundamentalGroupoid.uniqueHomReal`,
  `PaperLib.FundamentalGroupoid.realEquivCodiscrete`: equivalences with
  `CategoryTheory.Codiscrete ℝ`.

## Main results

- `PaperLib.Path.isThinLoop_def`, `PaperLib.Path.isThinLoop_iff`,
  `PaperLib.Path.IsThinLoop.homotopic`, `PaperLib.Path.isThinLoop_refl`,
  `PaperLib.Path.IsThinLoop.symm`, `PaperLib.Path.IsThinLoop.cast`, `PaperLib.Path.IsThinLoop.map`,
  `PaperLib.Path.isThinLoop_trans_symm`, `PaperLib.Path.isThinLoop_symm_trans`.
- `PaperLib.Path.thinEquiv_def`, `PaperLib.Path.ThinEquiv.of_isThinLoop`,
  `PaperLib.Path.ThinEquiv.refl`, `PaperLib.Path.ThinEquiv.symm`, `PaperLib.Path.ThinEquiv.trans`,
  `PaperLib.Path.ThinEquiv.homotopic`, `PaperLib.Path.ThinEquiv.map`,
  `PaperLib.Path.IsThinLoop.thinEquiv_refl`.
- `PaperLib.Path.IsThinLoop.of_convex_range`, `PaperLib.Real.convex_range_path`,
  `PaperLib.Real.isThinLoop`, `PaperLib.Real.thinEquiv`, `PaperLib.unitInterval.isThinLoop`,
  `PaperLib.unitInterval.thinEquiv`.
- `PaperLib.Path.thinEquiv_reparam`, `PaperLib.Path.thinEquiv_trans_refl`,
  `PaperLib.Path.thinEquiv_refl_trans`, `PaperLib.Path.thinEquiv_subpath_trans_subpath`,
  `PaperLib.Path.thinEquiv_trans_assoc`, `PaperLib.Path.ThinEquiv.whisker_left`,
  `PaperLib.Path.ThinEquiv.whisker_right`, `PaperLib.Path.ThinEquiv.trans_congr`,
  `PaperLib.Path.ThinEquiv.symm_congr`.
- `PaperLib.ThinFundamentalGroupoid.id_eq_path_refl`, `PaperLib.ThinFundamentalGroupoid.comp_eq`,
  `PaperLib.ThinFundamentalGroupoid.inv_eq`,
  `PaperLib.ThinFundamentalGroupoid.quotient_subpath_trans`,
  `PaperLib.ThinFundamentalGroupoid.quotient_subpath_comp`,
  `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid_obj_bijective`,
  `PaperLib.ThinFundamentalGroupoid.instFullToFundamentalGroupoid`,
  `PaperLib.ThinFundamentalGroupoid.map_comp_toFundamentalGroupoid`.
- `PaperLib.Circle.not_thinEquiv_of_degree_ne`, `PaperLib.Circle.not_thinEquiv_expLoop_refl`,
  `PaperLib.Circle.not_isThinLoop_expLoop`.

## References

- J. W. Barrett, *Holonomy and path structures in general relativity and Yang-Mills theory*,
  Internat. J. Theoret. Phys. **30** (1991), 1171--1215, doi:10.1007/bf00671007.
- A. Caetano and R. F. Picken, *An axiomatic definition of holonomy*,
  Internat. J. Math. **5** (1994), 835--848, doi:10.1142/s0129167x94000425.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002).
-/

public section

noncomputable section

open CategoryTheory Set unitInterval

universe u v w

namespace PaperLib

/-! ### Bounded-image relative homotopies (internal engine) -/

namespace Path

open _root_.Path

section HomotopyIn

variable {X : Type u} [TopologicalSpace X]

private def HomotopyIn {a b : X} (s : Set X) (p q : Path a b) : Prop :=
  ∃ H : Path.Homotopy p q, range H ⊆ s

private lemma homotopyIn_refl {a b : X} {s : Set X} (p : Path a b) (hp : range p ⊆ s) :
    HomotopyIn s p p :=
  ⟨Homotopy.refl p, by
    rintro _ ⟨x, rfl⟩
    exact hp (mem_range_self x.2)⟩

private lemma HomotopyIn.mono {a b : X} {s t : Set X} {p q : Path a b}
    (h : HomotopyIn s p q) (hst : s ⊆ t) : HomotopyIn t p q :=
  let ⟨H, hH⟩ := h
  ⟨H, hH.trans hst⟩

private lemma HomotopyIn.symm {a b : X} {s : Set X} {p q : Path a b}
    (h : HomotopyIn s p q) : HomotopyIn s q p := by
  rcases h with ⟨H, hH⟩
  refine ⟨H.symm, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hH (mem_range_self (σ x.1, x.2))

private lemma HomotopyIn.symm₂ {a b : X} {s : Set X} {p q : Path a b}
    (h : HomotopyIn s p q) : HomotopyIn s p.symm q.symm := by
  rcases h with ⟨H, hH⟩
  refine ⟨H.symm₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hH (mem_range_self (x.1, σ x.2))

private lemma HomotopyIn.cast {a b : X} {s : Set X} {p q p' q' : Path a b}
    (h : HomotopyIn s p q) (hp : p = p') (hq : q = q') : HomotopyIn s p' q' := by
  rcases h with ⟨H, hH⟩
  refine ⟨H.cast hp hq, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hH (mem_range_self x)

private lemma HomotopyIn.trans {a b : X} {s : Set X} {p q r : Path a b}
    (h₁ : HomotopyIn s p q) (h₂ : HomotopyIn s q r) : HomotopyIn s p r := by
  rcases h₁ with ⟨H₁, hH₁⟩
  rcases h₂ with ⟨H₂, hH₂⟩
  refine ⟨H₁.trans H₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Homotopy.trans_apply]
  split_ifs with hx
  · exact hH₁ (mem_range_self _)
  · exact hH₂ (mem_range_self _)

private lemma HomotopyIn.hcomp {a b c : X} {s : Set X} {p₀ q₀ : Path a b} {p₁ q₁ : Path b c}
    (h₀ : HomotopyIn s p₀ q₀) (h₁ : HomotopyIn s p₁ q₁) :
    HomotopyIn s (p₀.trans p₁) (q₀.trans q₁) := by
  rcases h₀ with ⟨H₀, hH₀⟩
  rcases h₁ with ⟨H₁, hH₁⟩
  refine ⟨H₀.hcomp H₁, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Homotopy.hcomp_apply]
  split_ifs with hx
  · exact hH₀ (mem_range_self _)
  · exact hH₁ (mem_range_self _)

private lemma homotopyIn_reparam {a b : X} {s : Set X} (p : Path a b) (f : I → I)
    (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hp : range p ⊆ s) :
    HomotopyIn s p (p.reparam f hf hf₀ hf₁) :=
  ⟨Homotopy.reparam p f hf hf₀ hf₁, by
    rintro _ ⟨x, rfl⟩
    exact hp (mem_range_self _)⟩

private lemma homotopyIn_transRefl {a b : X} {s : Set X} (p : Path a b) (hp : range p ⊆ s) :
    HomotopyIn s (p.trans (Path.refl b)) p :=
  ((homotopyIn_reparam p _ (by fun_prop)
      (Subtype.ext Homotopy.transReflReparamAux_zero)
      (Subtype.ext Homotopy.transReflReparamAux_one) hp).cast
    rfl (Homotopy.trans_refl_reparam p).symm).symm

private lemma homotopyIn_reflTrans {a b : X} {s : Set X} (p : Path a b) (hp : range p ⊆ s) :
    HomotopyIn s ((Path.refl a).trans p) p :=
  (homotopyIn_transRefl p.symm (by simpa only [symm_range] using hp)).symm₂.cast (by simp) (by simp)

private lemma homotopyIn_transAssoc {a b c d : X} {s : Set X}
    (p : Path a b) (q : Path b c) (r : Path c d)
    (hp : range p ⊆ s) (hq : range q ⊆ s) (hr : range r ⊆ s) :
    HomotopyIn s ((p.trans q).trans r) (p.trans (q.trans r)) := by
  have hpqr : range (p.trans (q.trans r)) ⊆ s := by
    rw [trans_range, trans_range]
    exact union_subset hp (union_subset hq hr)
  exact ((homotopyIn_reparam (p.trans (q.trans r)) _ (by fun_prop)
      (Subtype.ext Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Homotopy.transAssocReparamAux_one) hpqr).cast
    rfl (Homotopy.trans_assoc_reparam p q r).symm).symm

private lemma homotopyIn_trans_symm {a b : X} {s : Set X} (p : Path a b) (hp : range p ⊆ s) :
    HomotopyIn s (p.trans p.symm) (Path.refl a) :=
  ⟨(Homotopy.reflTransSymm p).symm, by
    rintro _ ⟨x, rfl⟩
    exact hp (mem_range_self _)⟩

end HomotopyIn

/-! ### Thin loops and thin equivalence -/

section ThinDefs

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A loop `γ : Path a a` in a topological space `X` is **thin** if there exists an endpoint-fixing
homotopy `H` from `γ` to `Path.refl a` whose image `Set.range H` is contained in `Set.range γ`. -/
@[expose]
def IsThinLoop {a : X} (γ : Path a a) : Prop :=
  ∃ H : Path.Homotopy γ (Path.refl a), Set.range H ⊆ Set.range γ

/-- Definitional unfolding of `PaperLib.Path.IsThinLoop`. -/
theorem isThinLoop_def {a : X} (γ : Path a a) :
    IsThinLoop γ = ∃ H : Path.Homotopy γ (Path.refl a), Set.range H ⊆ Set.range γ :=
  rfl

/-- Characterization of `PaperLib.Path.IsThinLoop`. -/
@[grind =]
theorem isThinLoop_iff {a : X} (γ : Path a a) :
    IsThinLoop γ ↔ ∃ H : Path.Homotopy γ (Path.refl a), Set.range H ⊆ Set.range γ :=
  Iff.rfl

/-- Every thin loop is null-homotopic relative to its basepoint. -/
theorem IsThinLoop.homotopic {a : X} {γ : Path a a} (hγ : IsThinLoop γ) :
    γ.Homotopic (Path.refl a) :=
  let ⟨H, _⟩ := hγ
  ⟨H⟩

/-- The constant loop `Path.refl a` is thin. -/
theorem isThinLoop_refl (a : X) : IsThinLoop (Path.refl a) :=
  homotopyIn_refl (Path.refl a) Subset.rfl

/-- Reversing a thin loop yields a thin loop. -/
theorem IsThinLoop.symm {a : X} {γ : Path a a} (hγ : IsThinLoop γ) : IsThinLoop γ.symm := by
  have h : HomotopyIn (range γ.symm) γ.symm (Path.refl a).symm := by
    rw [symm_range]
    exact HomotopyIn.symm₂ hγ
  exact h

/-- Casting the basepoint of a thin loop along an equality preserves thinness. -/
theorem IsThinLoop.cast {a a' : X} {γ : Path a a} (hγ : IsThinLoop γ) (ha : a' = a) :
    IsThinLoop (γ.cast ha ha) := by
  subst ha
  exact hγ

/-- Continuous maps send thin loops to thin loops. -/
theorem IsThinLoop.map {a : X} {γ : Path a a} (hγ : IsThinLoop γ) (f : C(X, Y)) :
    IsThinLoop (γ.map f.continuous) := by
  rcases hγ with ⟨H, hH⟩
  have hrefl : (Path.refl a).map f.continuous = Path.refl (f a) := by
    ext
    rfl
  refine ⟨(H.map f).cast rfl hrefl, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := hH (mem_range_self x)
  exact ⟨t, by simp [Homotopy.cast_apply, Homotopy.map_apply, ← ht]⟩

/-- For any path `γ : Path a b`, the back-and-forth loop `γ.trans γ.symm` is thin. -/
theorem isThinLoop_trans_symm {a b : X} (γ : Path a b) : IsThinLoop (γ.trans γ.symm) :=
  homotopyIn_trans_symm γ (by rw [trans_range]; exact subset_union_left)

/-- For any path `γ : Path a b`, the back-and-forth loop `γ.symm.trans γ` is thin. -/
theorem isThinLoop_symm_trans {a b : X} (γ : Path a b) : IsThinLoop (γ.symm.trans γ) := by
  have h := isThinLoop_trans_symm γ.symm
  rwa [γ.symm_symm] at h

/-- Two paths `γ₀ γ₁ : Path a b` with common endpoints are **thinly equivalent** if there exists a
finite chain `β 0 = γ₀, …, β (Fin.last k) = γ₁` in `Path a b` such that each step loop
`(β j.castSucc).trans (β j.succ).symm` is thin. -/
@[expose]
def ThinEquiv {a b : X} (γ₀ γ₁ : Path a b) : Prop :=
  ∃ (k : ℕ) (β : Fin (k + 1) → Path a b),
    β 0 = γ₀ ∧ β (Fin.last k) = γ₁ ∧
      ∀ j : Fin k, IsThinLoop ((β j.castSucc).trans (β j.succ).symm)

/-- Definitional unfolding of `PaperLib.Path.ThinEquiv`. -/
theorem thinEquiv_def {a b : X} (γ₀ γ₁ : Path a b) :
    ThinEquiv γ₀ γ₁ =
      ∃ (k : ℕ) (β : Fin (k + 1) → Path a b),
        β 0 = γ₀ ∧ β (Fin.last k) = γ₁ ∧
          ∀ j : Fin k, IsThinLoop ((β j.castSucc).trans (β j.succ).symm) :=
  rfl

/-- Single-step criterion for `PaperLib.Path.ThinEquiv`: if `γ₀.trans γ₁.symm` is a thin loop,
then `γ₀` and `γ₁` are thinly equivalent. -/
theorem ThinEquiv.of_isThinLoop {a b : X} {γ₀ γ₁ : Path a b}
    (h : IsThinLoop (γ₀.trans γ₁.symm)) : ThinEquiv γ₀ γ₁ := by
  refine ⟨1, Fin.cases γ₀ (fun _ ↦ γ₁), rfl, rfl, fun j ↦ ?_⟩
  rw [Subsingleton.elim j 0]
  exact h

/-- Thin equivalence of paths is reflexive. -/
@[refl]
theorem ThinEquiv.refl {a b : X} (γ : Path a b) : ThinEquiv γ γ :=
  ⟨0, fun _ ↦ γ, rfl, rfl, fun j ↦ j.elim0⟩

/-- Thin equivalence of paths is symmetric. -/
@[symm]
theorem ThinEquiv.symm {a b : X} {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁) :
    ThinEquiv γ₁ γ₀ := by
  rcases h with ⟨k, β, h0, hk, hstep⟩
  refine ⟨k, fun i ↦ β i.rev, ?_, ?_, fun j ↦ ?_⟩
  · simpa only [Fin.rev_zero] using hk
  · simpa only [Fin.rev_last] using h0
  · dsimp only
    rw [Fin.rev_castSucc, Fin.rev_succ]
    have hrev := (hstep j.rev).symm
    rwa [Path.trans_symm, Path.symm_symm] at hrev

/-- Thin equivalence of paths is transitive. -/
@[trans]
theorem ThinEquiv.trans {a b : X} {γ₀ γ₁ γ₂ : Path a b}
    (h₀₁ : ThinEquiv γ₀ γ₁) (h₁₂ : ThinEquiv γ₁ γ₂) : ThinEquiv γ₀ γ₂ := by
  rcases h₀₁ with ⟨k₁, β₁, h₁0, h₁k, hstep₁⟩
  rcases h₁₂ with ⟨k₂, β₂, h₂0, h₂k, hstep₂⟩
  let β : Fin (k₁ + k₂ + 1) → Path a b := fun i ↦
    if h : (i : ℕ) ≤ k₁ then β₁ ⟨i, Nat.lt_succ_of_le h⟩ else β₂ ⟨(i : ℕ) - k₁, by omega⟩
  have hβ_le (i : Fin (k₁ + k₂ + 1)) (hi : (i : ℕ) ≤ k₁) :
      β i = β₁ ⟨i, Nat.lt_succ_of_le hi⟩ := by simp only [β, hi, ↓reduceDIte]
  have hβ_gt (i : Fin (k₁ + k₂ + 1)) (hi : ¬ (i : ℕ) ≤ k₁) :
      β i = β₂ ⟨(i : ℕ) - k₁, by omega⟩ := by simp only [β, hi, ↓reduceDIte]
  refine ⟨k₁ + k₂, β, ?_, ?_, fun j ↦ ?_⟩
  · rw [hβ_le 0 (Nat.zero_le k₁)]
    exact h₁0
  · by_cases hk₂ : k₂ = 0
    · have hle : ↑(Fin.last (k₁ + k₂)) ≤ k₁ := by simp [hk₂]
      rw [hβ_le _ hle]
      have hlast1 : (⟨↑(Fin.last (k₁ + k₂)), Nat.lt_succ_of_le hle⟩ : Fin (k₁ + 1)) =
          Fin.last k₁ := by
        ext; simp [hk₂]
      have hlast2 : (0 : Fin (k₂ + 1)) = Fin.last k₂ := by
        ext; simp [hk₂]
      rw [hlast1, h₁k, ← h₂0, hlast2, h₂k]
    · have hgt : ¬ (↑(Fin.last (k₁ + k₂)) ≤ k₁) := by simp; omega
      rw [hβ_gt _ hgt, ← h₂k]
      congr 1
      ext
      simp
  · by_cases hj : (j : ℕ) < k₁
    · rw [hβ_le j.castSucc (by rw [Fin.val_castSucc]; omega),
        hβ_le j.succ (by rw [Fin.val_succ]; omega)]
      exact hstep₁ ⟨j, hj⟩
    · by_cases hjeq : (j : ℕ) = k₁
      · have hk₂ : 0 < k₂ := by omega
        let z : Fin k₂ := ⟨0, hk₂⟩
        have hcs : ((j.castSucc : Fin (k₁ + k₂ + 1)) : ℕ) ≤ k₁ := by
          rw [Fin.val_castSucc]; omega
        have hs : ¬ (((j.succ : Fin (k₁ + k₂ + 1)) : ℕ) ≤ k₁) := by
          rw [Fin.val_succ]; omega
        rw [hβ_le j.castSucc hcs, hβ_gt j.succ hs]
        have h1 : β₁ ⟨↑j.castSucc, Nat.lt_succ_of_le hcs⟩ = β₂ z.castSucc := by
          have hfin : (⟨↑j.castSucc, Nat.lt_succ_of_le hcs⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
            ext; simp [hjeq]
          have hz0 : z.castSucc = 0 := by ext; simp [z]
          rw [hfin, h₁k, ← h₂0, hz0]
        have h2 : (⟨↑j.succ - k₁, by omega⟩ : Fin (k₂ + 1)) = z.succ := by
          ext; simp [z, hjeq]
        rw [h1, h2]
        exact hstep₂ z
      · let m : Fin k₂ := ⟨(j : ℕ) - k₁, by omega⟩
        have hcs : ¬ (((j.castSucc : Fin (k₁ + k₂ + 1)) : ℕ) ≤ k₁) := by
          rw [Fin.val_castSucc]; omega
        have hs : ¬ (((j.succ : Fin (k₁ + k₂ + 1)) : ℕ) ≤ k₁) := by
          rw [Fin.val_succ]; omega
        rw [hβ_gt j.castSucc hcs, hβ_gt j.succ hs]
        have hm1 : (⟨↑j.castSucc - k₁, by omega⟩ : Fin (k₂ + 1)) = m.castSucc := by
          ext; simp [m]
        have hm2 : (⟨↑j.succ - k₁, by omega⟩ : Fin (k₂ + 1)) = m.succ := by
          ext; simp [m]; omega
        rw [hm1, hm2]
        exact hstep₂ m

/-- `PaperLib.Path.ThinEquiv` is an equivalence relation on `Path a b`. -/
theorem ThinEquiv.equivalence (a b : X) : Equivalence (@ThinEquiv X _ a b) :=
  ⟨ThinEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- `IsEquiv` typeclass witness for `PaperLib.Path.ThinEquiv`. -/
instance instIsEquivThinEquiv (a b : X) : IsEquiv (Path a b) ThinEquiv where
  refl := ThinEquiv.refl
  symm _ _ := ThinEquiv.symm
  trans _ _ _ := ThinEquiv.trans

/-- Setoid on `Path a b` given by thin equivalence `PaperLib.Path.ThinEquiv`. -/
@[expose, instance_reducible]
def thinEquivSetoid (a b : X) : Setoid (Path a b) :=
  ⟨ThinEquiv, ThinEquiv.equivalence a b⟩

@[simp]
theorem thinEquivSetoid_r {a b : X} (γ₀ γ₁ : Path a b) :
    (thinEquivSetoid a b).r γ₀ γ₁ ↔ ThinEquiv γ₀ γ₁ :=
  Iff.rfl

/-- Induction principle reducing any reflexive-transitive relation on `PaperLib.Path.ThinEquiv` to
single thin-loop steps `IsThinLoop (u.trans v.symm)`. -/
theorem ThinEquiv.rel_of_isThinLoop {a b : X} {R : Path a b → Path a b → Prop}
    (hrefl : ∀ p, R p p) (htrans : ∀ {p q r}, R p q → R q r → R p r)
    (hstep : ∀ {u v : Path a b}, IsThinLoop (u.trans v.symm) → R u v)
    {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁) : R γ₀ γ₁ := by
  rcases h with ⟨k, β, rfl, rfl, hβ⟩
  exact Fin.induction (motive := fun i ↦ R (β 0) (β i)) (hrefl (β 0))
    (fun j ih ↦ htrans ih (hstep (hβ j))) (Fin.last k)

/-- Thinly equivalent paths are homotopic relative to their endpoints. -/
theorem ThinEquiv.homotopic {a b : X} {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁) :
    γ₀.Homotopic γ₁ := by
  refine h.rel_of_isThinLoop Homotopic.refl (fun h₁ h₂ ↦ h₁.trans h₂) fun {u v} huv ↦ ?_
  rw [← Homotopic.Quotient.eq]
  have hq : (Homotopic.Quotient.mk u).trans (Homotopic.Quotient.mk v).symm =
      Homotopic.Quotient.refl a := by
    rw [← Homotopic.Quotient.mk_symm, ← Homotopic.Quotient.mk_trans, ← Homotopic.Quotient.mk_refl,
      Homotopic.Quotient.eq]
    exact huv.homotopic
  calc
    Homotopic.Quotient.mk u
      = ((Homotopic.Quotient.mk u).trans (Homotopic.Quotient.mk v).symm).trans
          (Homotopic.Quotient.mk v) := by simp
    _ = (Homotopic.Quotient.refl a).trans (Homotopic.Quotient.mk v) := by rw [hq]
    _ = Homotopic.Quotient.mk v := by simp

/-- Casting endpoints along equalities preserves `PaperLib.Path.ThinEquiv`. -/
theorem ThinEquiv.cast {a a' b b' : X} {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁)
    (ha : a' = a) (hb : b' = b) : ThinEquiv (γ₀.cast ha hb) (γ₁.cast ha hb) := by
  subst ha hb
  exact h

/-- Continuous maps preserve thin equivalence of paths. -/
theorem ThinEquiv.map {a b : X} {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁) (f : C(X, Y)) :
    ThinEquiv (γ₀.map f.continuous) (γ₁.map f.continuous) := by
  refine h.rel_of_isThinLoop (R := fun p q ↦ ThinEquiv (p.map f.continuous) (q.map f.continuous))
    (fun _ ↦ ThinEquiv.refl _) (fun h₁ h₂ ↦ h₁.trans h₂)
    fun {u v} huv ↦ ThinEquiv.of_isThinLoop ?_
  have hmap := huv.map f
  rwa [Path.map_trans, ← Path.map_symm] at hmap

/-- Every thin loop `α : Path a a` is thinly equivalent to the constant loop `Path.refl a`. -/
theorem IsThinLoop.thinEquiv_refl {a : X} {α : Path a a} (hα : IsThinLoop α) :
    ThinEquiv α (Path.refl a) := by
  apply ThinEquiv.of_isThinLoop
  change HomotopyIn (range (α.trans (Path.refl a))) (α.trans (Path.refl a)) (Path.refl a)
  have hsub : range α ⊆ range (α.trans (Path.refl a)) := by
    rw [trans_range]
    exact subset_union_left
  exact (homotopyIn_transRefl α hsub).trans (HomotopyIn.mono hα hsub)

/-- For any path `γ : Path a b`, `γ.trans γ.symm` is thinly equivalent to `Path.refl a`. -/
theorem thinEquiv_trans_symm {a b : X} (γ : Path a b) :
    ThinEquiv (γ.trans γ.symm) (Path.refl a) :=
  (isThinLoop_trans_symm γ).thinEquiv_refl

/-- For any path `γ : Path a b`, `γ.symm.trans γ` is thinly equivalent to `Path.refl b`. -/
theorem thinEquiv_symm_trans {a b : X} (γ : Path a b) :
    ThinEquiv (γ.symm.trans γ) (Path.refl b) :=
  (isThinLoop_symm_trans γ).thinEquiv_refl

end ThinDefs

/-! ### Convexity engine: thin loops in convex ranges, `ℝ`, and `unitInterval` -/

/-- Any loop in a topological real vector space whose image `Set.range α` is convex is thin, via
the affine straight-line contraction to its basepoint. -/
theorem IsThinLoop.of_convex_range {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {x₀ : E} {α : Path x₀ x₀}
    (hconv : Convex ℝ (Set.range α)) : IsThinLoop α := by
  refine ⟨{
    toFun := fun p ↦ (1 - (p.1 : ℝ)) • α p.2 + (p.1 : ℝ) • x₀
    continuous_toFun := by fun_prop
    map_zero_left := fun t ↦ by simp
    map_one_left := fun t ↦ by simp
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl <;> simp [sub_smul]
  }, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hconv (mem_range_self p.2) α.source_mem_range
    (unitInterval.one_sub_nonneg p.1) (unitInterval.nonneg p.1) (sub_add_cancel 1 (p.1 : ℝ))

end Path

namespace Real

/-- The image `Set.range γ` of any continuous path `γ : Path a b` in `ℝ` is convex. -/
theorem convex_range_path {a b : ℝ} (γ : Path a b) : Convex ℝ (Set.range γ) := by
  rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ u v hu hv huv
  have hmem : u • γ t₁ + v • γ t₂ ∈ uIcc (γ.extend t₁) (γ.extend t₂) := by
    rw [γ.extend_extends', γ.extend_extends']
    exact convex_uIcc (γ t₁) (γ t₂) left_mem_uIcc right_mem_uIcc hu hv huv
  obtain ⟨r, -, hr⟩ :=
    intermediate_value_uIcc (γ.continuous_extend.continuousOn : ContinuousOn γ.extend (uIcc _ _))
      hmem
  rw [← γ.extend_range]
  exact ⟨r, hr⟩

/-- Every loop `α : Path x₀ x₀` in `ℝ` is thin. -/
theorem isThinLoop {x₀ : ℝ} (α : Path x₀ x₀) : Path.IsThinLoop α :=
  Path.IsThinLoop.of_convex_range (convex_range_path α)

/-- Any two paths `γ₀ γ₁ : Path a b` in `ℝ` with the same endpoints are thinly equivalent. -/
theorem thinEquiv {a b : ℝ} (γ₀ γ₁ : Path a b) : Path.ThinEquiv γ₀ γ₁ :=
  Path.ThinEquiv.of_isThinLoop (isThinLoop (γ₀.trans γ₁.symm))

end Real

namespace unitInterval

/-- Every loop `α : Path x₀ x₀` in the unit interval `I` is thin. -/
theorem isThinLoop {x₀ : unitInterval} (α : Path x₀ x₀) : Path.IsThinLoop α := by
  let ι : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let π : C(ℝ, unitInterval) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have hthin : Path.IsThinLoop (((α.map ι.continuous).map π.continuous).cast
      (Set.projIcc_val zero_le_one x₀).symm (Set.projIcc_val zero_le_one x₀).symm) :=
    ((Real.isThinLoop (α.map ι.continuous)).map π).cast (Set.projIcc_val zero_le_one x₀).symm
  have heq : ((α.map ι.continuous).map π.continuous).cast
      (Set.projIcc_val zero_le_one x₀).symm (Set.projIcc_val zero_le_one x₀).symm = α := by
    ext t
    exact congrArg Subtype.val (Set.projIcc_val zero_le_one (α t))
  rwa [heq] at hthin

/-- Any two paths `p₀ p₁ : Path s t` in the unit interval `I` with the same endpoints are thinly
equivalent. -/
theorem thinEquiv {s t : unitInterval} (p₀ p₁ : Path s t) : Path.ThinEquiv p₀ p₁ :=
  Path.ThinEquiv.of_isThinLoop (isThinLoop (p₀.trans p₁.symm))

end unitInterval

/-! ### Reparametrization, subpath concatenation, associativity, and whiskering -/

namespace Path

open _root_.Path

section GroupoidLaws

variable {X : Type u} [TopologicalSpace X]

/-- Every path `γ : Path a b` is thinly equivalent to any continuous endpoint-preserving
reparametrization `γ.reparam φ hφ h0 h1`. -/
theorem thinEquiv_reparam {a b : X} (γ : Path a b) (φ : unitInterval → unitInterval)
    (hφ : Continuous φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    ThinEquiv γ (γ.reparam φ hφ h0 h1) := by
  let pφ : Path (0 : unitInterval) 1 := ⟨⟨φ, hφ⟩, h0, h1⟩
  have hmap := ((unitInterval.thinEquiv Path.id pφ).map γ.toContinuousMap).cast
    γ.source.symm γ.target.symm
  have hid : (Path.id.map γ.continuous).cast γ.source.symm γ.target.symm = γ := by
    ext t; rfl
  have hpφ : (pφ.map γ.continuous).cast γ.source.symm γ.target.symm = γ.reparam φ hφ h0 h1 := by
    ext t; rfl
  rwa [hid, hpφ] at hmap

/-- Right unit law up to thin equivalence: `γ.trans (Path.refl b)` is thinly equivalent to `γ`. -/
theorem thinEquiv_trans_refl {a b : X} (γ : Path a b) :
    ThinEquiv (γ.trans (Path.refl b)) γ := by
  rw [Homotopy.trans_refl_reparam γ]
  exact (thinEquiv_reparam γ _ _ _ _).symm

/-- Left unit law up to thin equivalence: `(Path.refl a).trans γ` is thinly equivalent to `γ`. -/
theorem thinEquiv_refl_trans {a b : X} (γ : Path a b) :
    ThinEquiv ((Path.refl a).trans γ) γ := by
  let p₀ : Path (0 : unitInterval) 1 := (Path.refl 0).trans Path.id
  have hmap := ((unitInterval.thinEquiv p₀ Path.id).map γ.toContinuousMap).cast
    γ.source.symm γ.target.symm
  have hp₀ : (p₀.map γ.continuous).cast γ.source.symm γ.target.symm = (Path.refl a).trans γ := by
    ext t
    simp only [p₀, cast_coe, map_coe, Function.comp_apply, trans_apply]
    split_ifs <;> simp
  have hid : (Path.id.map γ.continuous).cast γ.source.symm γ.target.symm = γ := by
    ext t; rfl
  rwa [hp₀, hid] at hmap

/-- Concatenating adjacent subpaths `γ.subpath t₀ t₁` and `γ.subpath t₁ t₂` is thinly equivalent to
`γ.subpath t₀ t₂`. -/
theorem thinEquiv_subpath_trans_subpath {a b : X} (γ : Path a b) (t₀ t₁ t₂ : unitInterval) :
    ThinEquiv ((γ.subpath t₀ t₁).trans (γ.subpath t₁ t₂)) (γ.subpath t₀ t₂) := by
  let q₁ : Path t₀ t₁ :=
    { toFun := Icc.convexComb t₀ t₁, source' := by simp, target' := by simp }
  let q₂ : Path t₁ t₂ :=
    { toFun := Icc.convexComb t₁ t₂, source' := by simp, target' := by simp }
  let p₀ : Path t₀ t₂ := q₁.trans q₂
  let p₁ : Path t₀ t₂ :=
    { toFun := Icc.convexComb t₀ t₂, source' := by simp, target' := by simp }
  have hmap := (unitInterval.thinEquiv p₀ p₁).map γ.toContinuousMap
  have hp₀ : p₀.map γ.continuous = (γ.subpath t₀ t₁).trans (γ.subpath t₁ t₂) := by
    rw [show p₀ = q₁.trans q₂ from rfl, map_trans]
    rfl
  have hp₁ : p₁.map γ.continuous = γ.subpath t₀ t₂ := rfl
  rwa [hp₀, hp₁] at hmap

/-- Path concatenation is associative up to thin equivalence. -/
theorem thinEquiv_trans_assoc {a b c d : X} (p : Path a b) (q : Path b c) (r : Path c d) :
    ThinEquiv ((p.trans q).trans r) (p.trans (q.trans r)) := by
  rw [Homotopy.trans_assoc_reparam p q r]
  exact (thinEquiv_reparam (p.trans (q.trans r)) _ _ _ _).symm

/-- Left whiskering preserves `PaperLib.Path.ThinEquiv`. -/
theorem ThinEquiv.whisker_left {a b c : X} (η : Path c a) {γ₀ γ₁ : Path a b}
    (h : ThinEquiv γ₀ γ₁) : ThinEquiv (η.trans γ₀) (η.trans γ₁) := by
  refine h.rel_of_isThinLoop (R := fun p q ↦ ThinEquiv (η.trans p) (η.trans q))
    (fun _ ↦ ThinEquiv.refl _) (fun h₁ h₂ ↦ h₁.trans h₂)
    fun {u v} huv ↦ ThinEquiv.of_isThinLoop ?_
  let L := (η.trans u).trans (η.trans v).symm
  change HomotopyIn (range L) L (Path.refl c)
  have hη : range η ⊆ range L := by
    simp only [L, trans_range, symm_range]
    exact subset_union_of_subset_left subset_union_left _
  have hu : range u ⊆ range L := by
    simp only [L, trans_range, symm_range]
    exact subset_union_of_subset_left subset_union_right _
  have hv : range v ⊆ range L := by
    simp only [L, trans_range, symm_range]
    exact subset_union_of_subset_right subset_union_right _
  have hηs : range η.symm ⊆ range L := by rwa [symm_range]
  have huv_in : HomotopyIn (range L) (u.trans v.symm) (Path.refl a) :=
    HomotopyIn.mono huv (by rw [trans_range, symm_range]; exact union_subset hu hv)
  have h0 : L = (η.trans u).trans (v.symm.trans η.symm) :=
    congrArg (η.trans u).trans (Path.trans_symm η v)
  have h1 : HomotopyIn (range L) ((η.trans u).trans (v.symm.trans η.symm))
      (η.trans ((u.trans v.symm).trans η.symm)) :=
    (homotopyIn_transAssoc η u (v.symm.trans η.symm) hη hu
      (by rw [trans_range, symm_range]; exact union_subset hv hηs)).trans
      ((homotopyIn_refl η hη).hcomp
        (homotopyIn_transAssoc u v.symm η.symm hu (by rwa [symm_range]) hηs).symm)
  have h2 : HomotopyIn (range L) (η.trans ((u.trans v.symm).trans η.symm))
      (η.trans ((Path.refl a).trans η.symm)) :=
    (homotopyIn_refl η hη).hcomp (huv_in.hcomp (homotopyIn_refl η.symm hηs))
  have h3 : HomotopyIn (range L) (η.trans ((Path.refl a).trans η.symm)) (η.trans η.symm) :=
    (homotopyIn_refl η hη).hcomp (homotopyIn_reflTrans η.symm hηs)
  have h4 : HomotopyIn (range L) (η.trans η.symm) (Path.refl c) :=
    homotopyIn_trans_symm η hη
  exact (h1.trans (h2.trans (h3.trans h4))).cast h0.symm rfl

/-- Right whiskering preserves `PaperLib.Path.ThinEquiv`. -/
theorem ThinEquiv.whisker_right {a b d : X} {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁)
    (η : Path b d) : ThinEquiv (γ₀.trans η) (γ₁.trans η) := by
  refine h.rel_of_isThinLoop (R := fun p q ↦ ThinEquiv (p.trans η) (q.trans η))
    (fun _ ↦ ThinEquiv.refl _) (fun h₁ h₂ ↦ h₁.trans h₂)
    fun {u v} huv ↦ ThinEquiv.of_isThinLoop ?_
  let R := (u.trans η).trans (v.trans η).symm
  change HomotopyIn (range R) R (Path.refl a)
  have hu : range u ⊆ range R := by
    simp only [R, trans_range, symm_range]
    exact subset_union_of_subset_left subset_union_left _
  have hη : range η ⊆ range R := by
    simp only [R, trans_range, symm_range]
    exact subset_union_of_subset_left subset_union_right _
  have hv : range v ⊆ range R := by
    simp only [R, trans_range, symm_range]
    exact subset_union_of_subset_right subset_union_left _
  have hvs : range v.symm ⊆ range R := by rwa [symm_range]
  have huv_in : HomotopyIn (range R) (u.trans v.symm) (Path.refl a) :=
    HomotopyIn.mono huv (by rw [trans_range, symm_range]; exact union_subset hu hv)
  have h0 : R = (u.trans η).trans (η.symm.trans v.symm) :=
    congrArg (u.trans η).trans (Path.trans_symm v η)
  have h1 : HomotopyIn (range R) ((u.trans η).trans (η.symm.trans v.symm))
      (u.trans ((η.trans η.symm).trans v.symm)) :=
    (homotopyIn_transAssoc u η (η.symm.trans v.symm) hu hη
      (by rw [trans_range, symm_range]; exact union_subset hη hvs)).trans
      ((homotopyIn_refl u hu).hcomp
        (homotopyIn_transAssoc η η.symm v.symm hη (by rwa [symm_range]) hvs).symm)
  have h2 : HomotopyIn (range R) (u.trans ((η.trans η.symm).trans v.symm))
      (u.trans ((Path.refl b).trans v.symm)) :=
    (homotopyIn_refl u hu).hcomp
      ((homotopyIn_trans_symm η hη).hcomp (homotopyIn_refl v.symm hvs))
  have h3 : HomotopyIn (range R) (u.trans ((Path.refl b).trans v.symm)) (u.trans v.symm) :=
    (homotopyIn_refl u hu).hcomp (homotopyIn_reflTrans v.symm hvs)
  exact (h1.trans (h2.trans (h3.trans huv_in))).cast h0.symm rfl

/-- Path concatenation respects `PaperLib.Path.ThinEquiv` in both arguments. -/
theorem ThinEquiv.trans_congr {a b c : X} {p₀ p₁ : Path a b} {q₀ q₁ : Path b c}
    (hp : ThinEquiv p₀ p₁) (hq : ThinEquiv q₀ q₁) :
    ThinEquiv (p₀.trans q₀) (p₁.trans q₁) :=
  (hp.whisker_right q₀).trans (hq.whisker_left p₁)

/-- Path reversal respects `PaperLib.Path.ThinEquiv`. -/
theorem ThinEquiv.symm_congr {a b : X} {γ₀ γ₁ : Path a b} (h : ThinEquiv γ₀ γ₁) :
    ThinEquiv γ₀.symm γ₁.symm :=
  ((thinEquiv_trans_refl γ₀.symm).symm.trans
    ((thinEquiv_trans_symm γ₁).symm.whisker_left γ₀.symm)).trans <|
    ((thinEquiv_trans_assoc γ₀.symm γ₁ γ₁.symm).symm.trans
      ((h.symm.whisker_left γ₀.symm).whisker_right γ₁.symm)).trans <|
      ((thinEquiv_symm_trans γ₀).whisker_right γ₁.symm).trans (thinEquiv_refl_trans γ₁.symm)

end GroupoidLaws

end Path

/-! ### The thin fundamental groupoid -/

/-- The **thin fundamental groupoid** $\Pi_1^{\mathrm{thin}}(X)$ of a topological space `X`: objects
are points of `X` wrapped in `PaperLib.ThinFundamentalGroupoid X`, and morphisms `x ⟶ y` are
continuous paths `Path x.as y.as` modulo thin equivalence `PaperLib.Path.thinEquivSetoid x.as y.as`.
-/
@[ext]
structure ThinFundamentalGroupoid (X : Type u) where
  /-- Underlying point in `X` of an object of `PaperLib.ThinFundamentalGroupoid X`. -/
  as : X

namespace ThinFundamentalGroupoid

/-- Canonical bijection between `PaperLib.ThinFundamentalGroupoid X` and the underlying type `X`.
-/
@[expose, simps]
def equiv (X : Type u) : ThinFundamentalGroupoid X ≃ X where
  toFun x := x.as
  invFun x := .mk x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Emptiness equivalence between `PaperLib.ThinFundamentalGroupoid X` and `X`. -/
lemma isEmpty_iff (X : Type u) : IsEmpty (ThinFundamentalGroupoid X) ↔ IsEmpty X :=
  (equiv X).isEmpty_congr

/-- `PaperLib.ThinFundamentalGroupoid X` is empty when `X` is empty. -/
instance instIsEmpty (X : Type u) [IsEmpty X] : IsEmpty (ThinFundamentalGroupoid X) :=
  (equiv X).isEmpty

/-- Nonemptiness equivalence between `PaperLib.ThinFundamentalGroupoid X` and `X`. -/
lemma nonempty_iff (X : Type u) : Nonempty (ThinFundamentalGroupoid X) ↔ Nonempty X :=
  (equiv X).nonempty_congr

/-- `PaperLib.ThinFundamentalGroupoid X` is nonempty when `X` is nonempty. -/
instance instNonempty (X : Type u) [Nonempty X] : Nonempty (ThinFundamentalGroupoid X) :=
  (equiv X).nonempty

/-- Subsingleton equivalence between `PaperLib.ThinFundamentalGroupoid X` and `X`. -/
lemma subsingleton_iff (X : Type u) :
    Subsingleton (ThinFundamentalGroupoid X) ↔ Subsingleton X :=
  (equiv X).subsingleton_congr

/-- `PaperLib.ThinFundamentalGroupoid X` is a subsingleton when `X` is a subsingleton. -/
instance instSubsingleton (X : Type u) [Subsingleton X] :
    Subsingleton (ThinFundamentalGroupoid X) :=
  (equiv X).subsingleton

/-- `PaperLib.ThinFundamentalGroupoid X` is inhabited whenever `X` is inhabited. -/
instance instInhabited {X : Type u} [Inhabited X] : Inhabited (ThinFundamentalGroupoid X) :=
  ⟨⟨default⟩⟩

section Groupoid

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Groupoid structure on `PaperLib.ThinFundamentalGroupoid X` with morphisms given by
`Path x.as y.as` modulo `PaperLib.Path.thinEquivSetoid x.as y.as`. -/
instance instGroupoid : Groupoid (ThinFundamentalGroupoid X) where
  Hom x y := Quotient (Path.thinEquivSetoid x.as y.as)
  id x := Quotient.mk (Path.thinEquivSetoid x.as x.as) (Path.refl x.as)
  comp {x y z} :=
    Quotient.lift₂
      (fun (p : Path x.as y.as) (q : Path y.as z.as) ↦
        Quotient.mk (Path.thinEquivSetoid x.as z.as) (p.trans q))
      (fun _ _ _ _ hp hq ↦ Quotient.sound (hp.trans_congr hq))
  id_comp := by rintro x y ⟨p⟩; exact Quotient.sound (Path.thinEquiv_refl_trans p)
  comp_id := by rintro x y ⟨p⟩; exact Quotient.sound (Path.thinEquiv_trans_refl p)
  assoc := by rintro w x y z ⟨p⟩ ⟨q⟩ ⟨r⟩; exact Quotient.sound (Path.thinEquiv_trans_assoc p q r)
  inv {x y} :=
    Quotient.lift
      (fun (p : Path x.as y.as) ↦ Quotient.mk (Path.thinEquivSetoid y.as x.as) p.symm)
      (fun _ _ hp ↦ Quotient.sound hp.symm_congr)
  inv_comp := by rintro x y ⟨p⟩; exact Quotient.sound (Path.thinEquiv_symm_trans p)
  comp_inv := by rintro x y ⟨p⟩; exact Quotient.sound (Path.thinEquiv_trans_symm p)

/-- The identity arrow at `x` in `PaperLib.ThinFundamentalGroupoid X` is the class of
`Path.refl x.as`. -/
@[simp]
theorem id_eq_path_refl (x : ThinFundamentalGroupoid X) :
    (𝟙 x : x ⟶ x) = Quotient.mk (Path.thinEquivSetoid x.as x.as) (Path.refl x.as) :=
  rfl

/-- Composition of thin path classes in `PaperLib.ThinFundamentalGroupoid X` corresponds to path
concatenation. -/
@[simp]
theorem comp_eq {a b c : X} (p : Path a b) (q : Path b c) :
    @CategoryStruct.comp (ThinFundamentalGroupoid X) _ (mk a) (mk b) (mk c)
      (Quotient.mk (Path.thinEquivSetoid a b) p)
      (Quotient.mk (Path.thinEquivSetoid b c) q) =
        Quotient.mk (Path.thinEquivSetoid a c) (p.trans q) :=
  rfl

/-- Inversion of a thin path class in `PaperLib.ThinFundamentalGroupoid X` corresponds to path
reversal. -/
@[simp]
theorem inv_eq {a b : X} (p : Path a b) :
    @CategoryTheory.inv (ThinFundamentalGroupoid X) _ (mk a) (mk b)
      (Quotient.mk (Path.thinEquivSetoid a b) p) _ =
        Quotient.mk (Path.thinEquivSetoid b a) p.symm :=
  (Groupoid.inv_eq_inv (X := mk a) (Y := mk b) (Quotient.mk (Path.thinEquivSetoid a b) p)).symm

@[simp]
theorem quotient_refl_trans {a b : X} (p : Path a b) :
    Quotient.mk (Path.thinEquivSetoid a b) ((Path.refl a).trans p) =
      Quotient.mk (Path.thinEquivSetoid a b) p :=
  Quotient.sound (Path.thinEquiv_refl_trans p)

@[simp]
theorem quotient_trans_refl {a b : X} (p : Path a b) :
    Quotient.mk (Path.thinEquivSetoid a b) (p.trans (Path.refl b)) =
      Quotient.mk (Path.thinEquivSetoid a b) p :=
  Quotient.sound (Path.thinEquiv_trans_refl p)

@[simp]
theorem quotient_trans_symm {a b : X} (p : Path a b) :
    Quotient.mk (Path.thinEquivSetoid a a) (p.trans p.symm) =
      Quotient.mk (Path.thinEquivSetoid a a) (Path.refl a) :=
  Quotient.sound (Path.thinEquiv_trans_symm p)

@[simp]
theorem quotient_symm_trans {a b : X} (p : Path a b) :
    Quotient.mk (Path.thinEquivSetoid b b) (p.symm.trans p) =
      Quotient.mk (Path.thinEquivSetoid b b) (Path.refl b) :=
  Quotient.sound (Path.thinEquiv_symm_trans p)

@[simp]
theorem quotient_subpath_trans {a b : X} (γ : Path a b) (t₀ t₁ t₂ : unitInterval) :
    Quotient.mk (Path.thinEquivSetoid (γ t₀) (γ t₂))
        ((γ.subpath t₀ t₁).trans (γ.subpath t₁ t₂)) =
      Quotient.mk (Path.thinEquivSetoid (γ t₀) (γ t₂)) (γ.subpath t₀ t₂) :=
  Quotient.sound (Path.thinEquiv_subpath_trans_subpath γ t₀ t₁ t₂)

/-- Composing thin classes of consecutive subpaths `γ.subpath t₀ t₁` and `γ.subpath t₁ t₂` in
`PaperLib.ThinFundamentalGroupoid X` yields the thin class of `γ.subpath t₀ t₂`. -/
theorem quotient_subpath_comp {a b : X} (γ : Path a b) (t₀ t₁ t₂ : unitInterval) :
    @CategoryStruct.comp (ThinFundamentalGroupoid X) _ (mk (γ t₀)) (mk (γ t₁)) (mk (γ t₂))
      (Quotient.mk (Path.thinEquivSetoid (γ t₀) (γ t₁)) (γ.subpath t₀ t₁))
      (Quotient.mk (Path.thinEquivSetoid (γ t₁) (γ t₂)) (γ.subpath t₁ t₂)) =
      Quotient.mk (Path.thinEquivSetoid (γ t₀) (γ t₂)) (γ.subpath t₀ t₂) := by
  simp

/-- Functor on `PaperLib.ThinFundamentalGroupoid` induced by a continuous map `f : C(X, Y)`. -/
@[expose, simps]
def map (f : C(X, Y)) : ThinFundamentalGroupoid X ⥤ ThinFundamentalGroupoid Y where
  obj x := ⟨f x.as⟩
  map {x y} :=
    Quotient.lift
      (fun (p : Path x.as y.as) ↦
        Quotient.mk (Path.thinEquivSetoid (f x.as) (f y.as)) (p.map f.continuous))
      (fun _ _ hp ↦ Quotient.sound (hp.map f))
  map_id x := by
    apply Quotient.sound
    have hrefl : (Path.refl x.as).map f.continuous = Path.refl (f x.as) := by ext; rfl
    rw [hrefl]
  map_comp := by
    rintro x y z ⟨p⟩ ⟨q⟩
    change Quotient.mk _ ((p.trans q).map f.continuous) =
      Quotient.mk _ ((p.map f.continuous).trans (q.map f.continuous))
    rw [p.map_trans q f.continuous]

@[simp]
theorem map_mk {x y : ThinFundamentalGroupoid X} (f : C(X, Y)) (p : Path x.as y.as) :
    (map f).map (Quotient.mk (Path.thinEquivSetoid x.as y.as) p : x ⟶ y) =
      Quotient.mk (Path.thinEquivSetoid (f x.as) (f y.as)) (p.map f.continuous) :=
  rfl

@[simp]
protected theorem map_id : map (.id X) = 𝟭 (ThinFundamentalGroupoid X) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  rintro ⟨x⟩ ⟨y⟩ q
  induction q using Quotient.ind with
  | _ p =>
    erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    rfl

@[simp]
protected theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = map f ⋙ map g := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  rintro ⟨x⟩ ⟨y⟩ q
  induction q using Quotient.ind with
  | _ p =>
    erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    rfl

end Groupoid

section Projection

/-- Canonical projection functor from the thin fundamental groupoid
`PaperLib.ThinFundamentalGroupoid X` onto the ordinary fundamental groupoid
`FundamentalGroupoid X`. -/
@[expose, simps]
def toFundamentalGroupoid (X : Type u) [TopologicalSpace X] :
    ThinFundamentalGroupoid X ⥤ FundamentalGroupoid X where
  obj x := ⟨x.as⟩
  map {x y} :=
    Quotient.lift
      (fun (p : Path x.as y.as) ↦ Path.Homotopic.Quotient.mk p)
      (fun _ _ hp ↦ Path.Homotopic.Quotient.eq.mpr hp.homotopic)
  map_id _ := rfl
  map_comp := by rintro x y z ⟨p⟩ ⟨q⟩; rfl

@[simp]
theorem toFundamentalGroupoid_map_mk {X : Type u} [TopologicalSpace X]
    {x y : ThinFundamentalGroupoid X} (p : Path x.as y.as) :
    (toFundamentalGroupoid X).map (Quotient.mk (Path.thinEquivSetoid x.as y.as) p : x ⟶ y) =
      Path.Homotopic.Quotient.mk p :=
  rfl

/-- The canonical projection functor `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid X` is
bijective on objects. -/
theorem toFundamentalGroupoid_obj_bijective (X : Type u) [TopologicalSpace X] :
    Function.Bijective (toFundamentalGroupoid X).obj :=
  ⟨fun _ _ h ↦ ThinFundamentalGroupoid.ext (congrArg FundamentalGroupoid.as h),
    fun y ↦ ⟨⟨y.as⟩, rfl⟩⟩

/-- The canonical projection functor `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid X` is
surjective on objects. -/
theorem toFundamentalGroupoid_obj_surjective (X : Type u) [TopologicalSpace X] :
    Function.Surjective (toFundamentalGroupoid X).obj :=
  (toFundamentalGroupoid_obj_bijective X).2

/-- The canonical projection functor `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid X` is
full (surjective on every hom-set). -/
instance instFullToFundamentalGroupoid (X : Type u) [TopologicalSpace X] :
    (toFundamentalGroupoid X).Full where
  map_surjective {x y} q := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk p => exact ⟨Quotient.mk (Path.thinEquivSetoid x.as y.as) p, rfl⟩

/-- Naturality of `PaperLib.ThinFundamentalGroupoid.toFundamentalGroupoid` with respect to
continuous maps `f : C(X, Y)`. -/
theorem map_comp_toFundamentalGroupoid {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    map f ⋙ toFundamentalGroupoid Y = toFundamentalGroupoid X ⋙ FundamentalGroupoid.map f := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  rintro ⟨x⟩ ⟨y⟩ q
  induction q using Quotient.ind with
  | _ p =>
    erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    rfl

end Projection

/-! ### Equivalences with `Codiscrete ℝ` on the real line -/

/-- Between any two points of `ℝ`, there is a unique morphism in
`PaperLib.ThinFundamentalGroupoid ℝ`. -/
instance instUniqueHomReal (x y : ThinFundamentalGroupoid ℝ) :
    Unique (x ⟶ y) where
  default := Quotient.mk (Path.thinEquivSetoid x.as y.as)
    { toFun := fun t ↦ (1 - (t : ℝ)) * x.as + (t : ℝ) * y.as
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  uniq := by
    rintro ⟨p⟩
    exact Quotient.sound (Real.thinEquiv p _)

/-- Canonical equivalence of categories between `PaperLib.ThinFundamentalGroupoid ℝ` and the
codiscrete groupoid `CategoryTheory.Codiscrete ℝ`. -/
@[expose]
def realEquivCodiscrete :
    ThinFundamentalGroupoid ℝ ≌ CategoryTheory.Codiscrete ℝ where
  functor := CategoryTheory.Codiscrete.functor ThinFundamentalGroupoid.as
  inverse := {
    obj := fun x ↦ ⟨x.as⟩
    map := fun {x y} _ ↦ Quotient.mk (Path.thinEquivSetoid x.as y.as)
      { toFun := fun t ↦ (1 - (t : ℝ)) * x.as + (t : ℝ) * y.as
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    map_id := fun _ ↦ Subsingleton.elim _ _
    map_comp := fun _ _ ↦ Subsingleton.elim _ _
  }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := CategoryTheory.Codiscrete.natIso
  functor_unitIso_comp _ := Subsingleton.elim _ _

end ThinFundamentalGroupoid

namespace FundamentalGroupoid

open _root_.FundamentalGroupoid

/-- Between any two points of `ℝ`, there is a unique morphism in `FundamentalGroupoid ℝ`. -/
@[expose, instance_reducible]
def uniqueHomReal (x y : FundamentalGroupoid ℝ) :
    Unique (x ⟶ y) where
  default := Path.Homotopic.Quotient.mk
    { toFun := fun t ↦ (1 - (t : ℝ)) * x.as + (t : ℝ) * y.as
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  uniq f := by
    induction f using Path.Homotopic.Quotient.ind with
    | mk p =>
      exact Path.Homotopic.Quotient.eq.mpr
        (Real.thinEquiv p _).homotopic

/-- Canonical equivalence of categories between `FundamentalGroupoid ℝ` and the codiscrete groupoid
`CategoryTheory.Codiscrete ℝ`. -/
@[expose]
def realEquivCodiscrete :
    FundamentalGroupoid ℝ ≌ CategoryTheory.Codiscrete ℝ :=
  let _inst := uniqueHomReal
  { functor := CategoryTheory.Codiscrete.functor as
    inverse := {
      obj := fun x ↦ ⟨x.as⟩
      map := fun {x y} _ ↦ Path.Homotopic.Quotient.mk
        { toFun := fun t ↦ (1 - (t : ℝ)) * x.as + (t : ℝ) * y.as
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _
    }
    unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun _ ↦ Subsingleton.elim _ _)
    counitIso := CategoryTheory.Codiscrete.natIso
    functor_unitIso_comp _ := Subsingleton.elim _ _ }

end FundamentalGroupoid

/-! ### Negative witnesses on `Circle` -/

namespace Circle

open _root_.Circle

/-- Two based loops in `Circle` with distinct winding degrees are not thinly equivalent. -/
theorem not_thinEquiv_of_degree_ne {x : Circle} {γ₀ γ₁ : Path x x}
    (h : degree γ₀ ≠ degree γ₁) : ¬ Path.ThinEquiv γ₀ γ₁ :=
  fun hthin ↦ h (degree_eq_of_homotopic hthin.homotopic)

/-- The counterclockwise generator `Circle.expLoop` and the constant loop `Path.refl 1` on `Circle`
are not thinly equivalent. -/
theorem not_thinEquiv_expLoop_refl :
    ¬ Path.ThinEquiv expLoop (Path.refl (1 : Circle)) := by
  apply not_thinEquiv_of_degree_ne
  rw [degree_expLoop, degree_refl]
  decide

/-- The counterclockwise loop `Circle.expLoop` on `Circle` is not a thin loop. -/
theorem not_isThinLoop_expLoop : ¬ Path.IsThinLoop expLoop :=
  fun h ↦ not_thinEquiv_expLoop_refl h.thinEquiv_refl

end Circle

end PaperLib

end
