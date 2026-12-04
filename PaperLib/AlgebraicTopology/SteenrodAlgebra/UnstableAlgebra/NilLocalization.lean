module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.UnstableAlgebra.Subalgebra
public import PaperLib.CategoryTheory.Functor.RankQuotientCommutation
public import Mathlib.CategoryTheory.Adjunction.Basic

import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius Isomorphisms, Nil-Localization, HLS Duality, and Rank Filtration Functors

Building on `PaperLib.AlgebraicTopology.SteenrodAlgebra.UnstableAlgebra.Subalgebra` and
`PaperLib.CategoryTheory.Functor.RankQuotientCommutation`, this module develops the nilpotency,
nil-localization, Henn–Lannes–Schwartz duality, and algebraic rank-filtration theory for unstable
Steenrod algebras $\mathcal{K}_p$:
1. Homogeneous Frobenius additivity `UnstableAlgebraCat.of_add_pow_prime_pow`, nil-kernel and
   Frobenius-surjective morphisms, Frobenius isomorphisms (`UnstableAlgebraHom.IsFIso`) with
   two-out-of-three cancellation at any prime $p$, sub-unstable-algebra inclusion criteria, and
   nilpotent vs nilclosed unstable algebras (`UnstableAlgebraCat.IsNilpotent`,
   `UnstableAlgebraCat.IsNilClosed`, `UnstableAlgebraHom.isIso_of_isFIso_of_isNilClosed`).
2. Discrete profinite Hom presheaves (`profiniteHomPresheaf`, `profiniteHomPresheafMap`), the (under
   standard Lean axioms) Henn–Lannes–Schwartz dual adjunction predicate (`IsHlsDualAdjunction`), and
   the
   algebraic rank-filtration endofunctors `alphaRankQuotient` ($\alpha\langle n\rangle$), proving
   unconditionally under standard Lean axioms nilclosure identification at $\top$, monomorphic
   filtration
   transitions, monomorphism preservation, and bounded transcendence degree preservation and
   stabilization.
3. Explicit `[Nontrivial]` non-vacuity and hypothesis-sharpness witnesses on
   `groundUnstableAlgebra p`, `UnstableAlgebraCat.classifyingCohomology p`, and
   `evenSubUnstableAlgebra p`.

## Main declarations

- `AlgebraicTopology.UnstableAlgebraHom.IsNilKernel`,
  `AlgebraicTopology.UnstableAlgebraHom.IsFrobeniusSurj`,
  `AlgebraicTopology.UnstableAlgebraHom.IsFIso`,
  `AlgebraicTopology.UnstableAlgebraHom.IsFIso.of_comp_right`,
  `AlgebraicTopology.UnstableAlgebraHom.IsFIso.of_comp_left`,
  `AlgebraicTopology.UnstableAlgebraCat.IsNilpotent`,
  `AlgebraicTopology.UnstableAlgebraCat.IsNilClosed`,
  `AlgebraicTopology.UnstableAlgebraHom.isIso_of_isFIso_of_isNilClosed`: $F$-isomorphisms,
  two-out-of-three cancellation, nilpotency, and nilclosed invertibility.
- `AlgebraicTopology.profiniteHomPresheaf`, `AlgebraicTopology.IsHlsDualAdjunction`,
  `AlgebraicTopology.alphaRankQuotient`, `AlgebraicTopology.alphaRankQuotientTransition`,
  `AlgebraicTopology.alphaRankQuotient_top_isFIso`,
  `AlgebraicTopology.alphaRankQuotient_mono_of_le`,
  `AlgebraicTopology.alphaRankQuotient_preserves_mono`,
  `AlgebraicTopology.mem_essImage_boundedRankInduction_alphaRankQuotient`,
  `AlgebraicTopology.isIso_alphaRankQuotientTransition_top_of_le`: profinite Hom presheaves,
  Henn–Lannes–Schwartz duality, and the rank-filtration endofunctors $\alpha\langle n\rangle$.
- `AlgebraicTopology.isNilpotent_groundUnstableAlgebra`,
  `AlgebraicTopology.not_isNilpotent_classifyingCohomology`,
  `AlgebraicTopology.isFIso_subtype_evenSubUnstableAlgebra`,
  `AlgebraicTopology.not_isNilClosed_evenSubUnstableAlgebra`: `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace CategoryTheory

section AnalyticRankFiltrationTransitions

universe w v

variable (𝔽 : Type v) [Field 𝔽]

/-- Top isomorphism $\mathrm{Id} \xrightarrow{\sim} \beta\langle\top\rangle$ restricted to the full
subcategory $\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ of analytic profinite presheaves. -/
noncomputable def rankAnalyticProfinitePresheafQuotientTopIso :
    𝟭 (analyticProfinitePresheafProp.{w, v} 𝔽).FullSubcategory ≅
      rankAnalyticProfinitePresheafQuotient.{w, v} 𝔽 ⊤ where
  hom :=
    { app := fun G ↦
        ObjectProperty.homMk ((rankProfinitePresheafQuotientTopIso.{w, v} 𝔽).hom.app G.obj)
      naturality := fun _ _ η ↦ InducedCategory.hom_ext <|
        (rankProfinitePresheafQuotientTopIso.{w, v} 𝔽).hom.naturality η.hom }
  inv :=
    { app := fun G ↦
        ObjectProperty.homMk ((rankProfinitePresheafQuotientTopIso.{w, v} 𝔽).inv.app G.obj)
      naturality := fun _ _ η ↦ InducedCategory.hom_ext <|
        (rankProfinitePresheafQuotientTopIso.{w, v} 𝔽).inv.naturality η.hom }
  hom_inv_id := NatTrans.ext <| funext fun G ↦ InducedCategory.hom_ext <|
    (rankProfinitePresheafQuotientTopIso.{w, v} 𝔽).hom_inv_id_app G.obj
  inv_hom_id := NatTrans.ext <| funext fun G ↦ InducedCategory.hom_ext <|
    (rankProfinitePresheafQuotientTopIso.{w, v} 𝔽).inv_hom_id_app G.obj

@[simp, grind =]
lemma rankAnalyticProfinitePresheafQuotientTopIso_hom_app_hom
    (G : (analyticProfinitePresheafProp.{w, v} 𝔽).FullSubcategory) :
    ((rankAnalyticProfinitePresheafQuotientTopIso.{w, v} 𝔽).hom.app G).hom =
      (rankProfinitePresheafQuotientPi 𝔽 ⊤).app G.obj := rfl

/-- Restricted transition natural transformation $\beta\langle n_2\rangle \Rightarrow
\beta\langle n_1\rangle$ on $\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ for $n_1 \le n_2$. -/
def rankAnalyticProfinitePresheafQuotientTransition {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    rankAnalyticProfinitePresheafQuotient.{w, v} 𝔽 n₂ ⟶
      rankAnalyticProfinitePresheafQuotient.{w, v} 𝔽 n₁ where
  app G := ObjectProperty.homMk ((rankProfinitePresheafQuotientTransition.{w, v} 𝔽 h).app G.obj)
  naturality _ _ η := InducedCategory.hom_ext <|
    (rankProfinitePresheafQuotientTransition.{w, v} 𝔽 h).naturality η.hom

@[simp, grind =]
lemma rankAnalyticProfinitePresheafQuotientTransition_app_hom {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂)
    (G : (analyticProfinitePresheafProp.{w, v} 𝔽).FullSubcategory) :
    ((rankAnalyticProfinitePresheafQuotientTransition.{w, v} 𝔽 h).app G).hom =
      (rankProfinitePresheafQuotientTransition 𝔽 h).app G.obj := rfl

end AnalyticRankFiltrationTransitions

end CategoryTheory

namespace AlgebraicTopology

open CategoryTheory Opposite
open scoped DirectSum

/-! ### Part 1: Frobenius Isomorphisms, 2-out-of-3 Cancellation, and Nilclosed Algebras -/

section FIsomorphismsAndNilclosed

universe u

private lemma commute_add_pow_prime_pow_of_zmod {p : ℕ} [hp : Fact p.Prime] {R : Type u}
    [Ring R] [Algebra (ZMod p) R] {x y : R} (hxy : Commute x y) :
    ∀ k : ℕ, (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k)
  | 0 => by simp
  | k + 1 => by
    have hp0 : (p : R) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) R) p, ZMod.natCast_self, map_zero]
    have hstep : ∀ u v : R, Commute u v → (u + v) ^ p = u ^ p + v ^ p := by
      intro u v huv
      obtain ⟨r, hr⟩ := huv.exists_add_pow_prime_eq hp.out
      rw [hr, hp0, zero_mul, zero_mul, zero_mul, add_zero]
    rw [pow_succ, pow_mul, commute_add_pow_prime_pow_of_zmod hxy k,
      hstep (x ^ (p ^ k)) (y ^ (p ^ k)) (hxy.pow_pow (p ^ k) (p ^ k)), ← pow_mul, ← pow_mul]

/-- Homogeneous Frobenius additivity in any unstable Steenrod algebra at a prime $p$: for any two
elements `a, b : A.carrier m` of the same degree $m$ and any $k \in \mathbb{N}$,
`(of m (a + b)) ^ (p ^ k) = (of m a) ^ (p ^ k) + (of m b) ^ (p ^ k)` in `⨁ n, A.carrier n`. -/
theorem UnstableAlgebraCat.of_add_pow_prime_pow {p : ℕ} [hp : Fact p.Prime]
    (A : UnstableAlgebraCat.{u} p) (m : ℕ) (a b : A.carrier m) (k : ℕ) :
    (DirectSum.of A.carrier m (a + b)) ^ (p ^ k) =
      (DirectSum.of A.carrier m a) ^ (p ^ k) + (DirectSum.of A.carrier m b) ^ (p ^ k) := by
  rw [map_add]
  rcases k with _ | k
  · simp
  · by_cases hcomm_case : Even m ∨ p = 2
    · have hcomm : Commute (DirectSum.of A.carrier m a) (DirectSum.of A.carrier m b) := by
        rw [commute_iff_eq, A.of_mul_of_comm]
        rcases hcomm_case with hm | rfl
        · rw [(hm.mul_left m).neg_one_pow, one_zsmul]
        · rcases Nat.even_or_odd (m * m) with hmm | hmm
          · rw [hmm.neg_one_pow, one_zsmul]
          · rw [hmm.neg_one_pow, ← Int.cast_smul_eq_zsmul (ZMod 2) (-1), Int.cast_neg,
              Int.cast_one]
            have hneg1 : (-1 : ZMod 2) = 1 := rfl
            rw [hneg1, one_smul]
      exact commute_add_pow_prime_pow_of_zmod hcomm (k + 1)
    · push Not at hcomm_case
      obtain ⟨hm_odd, hp_ne_two⟩ := hcomm_case
      have hsq : ∀ c : A.carrier m, (DirectSum.of A.carrier m c) ^ 2 = 0 := by
        intro c
        let z := DirectSum.of A.carrier m c
        have hz : z * z = - (z * z) := by
          have h := A.of_mul_of_comm m m c c
          rwa [(hm_odd.mul hm_odd).neg_one_pow, neg_one_zsmul] at h
        have h2 : (2 : ZMod p) • (z * z) = 0 := by
          have hadd : z * z + z * z = 0 := by
            nth_rw 1 [hz]
            exact neg_add_cancel (z * z)
          rwa [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p) 2, Nat.cast_two] at hadd
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
          have hp2 := hp.out.two_le
          omega
        rw [sq, ← one_smul (ZMod p) (z * z), ← inv_mul_cancel₀ h2ne, mul_smul, h2, smul_zero]
      have hpow0 : ∀ c : A.carrier m, (DirectSum.of A.carrier m c) ^ (p ^ (k + 1)) = 0 := by
        intro c
        have hge2 : 2 ≤ p ^ (k + 1) :=
          le_trans hp.out.two_le (Nat.le_self_pow (Nat.succ_ne_zero k) p)
        rw [← Nat.sub_add_cancel hge2, pow_add, hsq c, mul_zero]
      have hab0 := hpow0 (a + b)
      rw [map_add] at hab0
      rw [hab0, hpow0 a, hpow0 b, add_zero]

namespace UnstableAlgebraHom

variable {p : ℕ} {A B C : UnstableAlgebraCat.{u} p}

/-- A morphism `f : A ⟶ B` in `UnstableAlgebraCat p` has nilpotent kernel ($F$-monomorphism) if
every homogeneous element mapped to $0$ by `f` is nilpotent in `⨁ n, A.carrier n`. -/
def IsNilKernel (f : A ⟶ B) : Prop :=
  ∀ (d : ℕ) (x : A.carrier d), f.toLinearMap d x = 0 →
    _root_.IsNilpotent (DirectSum.of A.carrier d x)

@[grind =]
lemma isNilKernel_iff (f : A ⟶ B) :
    f.IsNilKernel ↔ ∀ (d : ℕ) (x : A.carrier d), f.toLinearMap d x = 0 →
      _root_.IsNilpotent (DirectSum.of A.carrier d x) := Iff.rfl

/-- Characterization of `IsNilKernel` via iterated graded cup powers `gCupPow`. -/
theorem isNilKernel_iff_gCupPow (f : A ⟶ B) :
    f.IsNilKernel ↔ ∀ (d : ℕ) (x : A.carrier d), f.toLinearMap d x = 0 →
      ∃ r : ℕ, gCupPow d x r = 0 := by
  simp_rw [isNilKernel_iff, A.isNilpotent_of_iff_exists_gCupPow_eq_zero]

/-- A morphism `f : A ⟶ B` in `UnstableAlgebraCat p` is Frobenius-surjective ($F$-epimorphism) if
for every homogeneous element `y : B.carrier d`, some $p^k$-th power `(of d y) ^ (p ^ k)` is the
image of a homogeneous element of `A`. -/
def IsFrobeniusSurj (f : A ⟶ B) : Prop :=
  ∀ (d : ℕ) (y : B.carrier d), ∃ (k m : ℕ) (x : A.carrier m),
    DirectSum.of B.carrier m (f.toLinearMap m x) = (DirectSum.of B.carrier d y) ^ (p ^ k)

@[grind =]
lemma isFrobeniusSurj_iff (f : A ⟶ B) :
    f.IsFrobeniusSurj ↔ ∀ (d : ℕ) (y : B.carrier d), ∃ (k m : ℕ) (x : A.carrier m),
      DirectSum.of B.carrier m (f.toLinearMap m x) = (DirectSum.of B.carrier d y) ^ (p ^ k) :=
  Iff.rfl

/-- For $p \ge 1$, `f.IsFrobeniusSurj` holds if and only if every homogeneous `y : B.carrier d` has
some iterated cup power `gCupPow d y (p ^ k - 1)` in the range of `f`. -/
theorem isFrobeniusSurj_iff_gCupPow (hp : 1 ≤ p) (f : A ⟶ B) :
    f.IsFrobeniusSurj ↔ ∀ (d : ℕ) (y : B.carrier d),
      ∃ (k : ℕ) (x : A.carrier (d + d * (p ^ k - 1))),
        f.toLinearMap (d + d * (p ^ k - 1)) x = gCupPow d y (p ^ k - 1) := by
  refine ⟨fun hf d y ↦ ?_, fun hf d y ↦ ?_⟩
  · obtain ⟨k, m, x, hx⟩ := hf d y
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    rw [← Nat.sub_add_cancel hpk, B.of_pow_succ] at hx
    refine ⟨k, (DirectSum.of A.carrier m x) (d + d * (p ^ k - 1)), ?_⟩
    have hgrade := congrArg (fun w : ⨁ n, B.carrier n ↦ w (d + d * (p ^ k - 1))) hx
    rw [← f.toDirectSumAlgHom_of, f.toDirectSumAlgHom_apply_grade] at hgrade
    simpa using hgrade
  · obtain ⟨k, x, hx⟩ := hf d y
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    refine ⟨k, d + d * (p ^ k - 1), x, ?_⟩
    rw [hx, ← B.of_pow_succ, Nat.sub_add_cancel hpk]

/-- A morphism `f : A ⟶ B` in `UnstableAlgebraCat p` is a Frobenius isomorphism ($F$-isomorphism)
if it has nilpotent kernel and is Frobenius-surjective. -/
def IsFIso (f : A ⟶ B) : Prop :=
  f.IsNilKernel ∧ f.IsFrobeniusSurj

@[simp, grind =]
lemma isFIso_iff (f : A ⟶ B) :
    f.IsFIso ↔ f.IsNilKernel ∧ f.IsFrobeniusSurj := Iff.rfl

theorem IsNilKernel.id (A : UnstableAlgebraCat.{u} p) : IsNilKernel (𝟙 A) :=
  fun _ x hx ↦ ⟨1, by
    rw [cat_id_toLinearMap, LinearMap.id_apply] at hx
    rw [hx, pow_one, map_zero]⟩

theorem IsFrobeniusSurj.id (A : UnstableAlgebraCat.{u} p) : IsFrobeniusSurj (𝟙 A) :=
  fun d y ↦ ⟨0, d, y, by simp⟩

/-- Identity morphisms are $F$-isomorphisms. -/
theorem IsFIso.id (A : UnstableAlgebraCat.{u} p) : IsFIso (𝟙 A) :=
  ⟨IsNilKernel.id A, IsFrobeniusSurj.id A⟩

/-- Categorical isomorphisms in `UnstableAlgebraCat p` are $F$-isomorphisms. -/
theorem IsFIso.of_isIso (f : A ⟶ B) [IsIso f] : f.IsFIso := by
  have hbij := (isIso_iff_bijective f).mp inferInstance
  refine ⟨fun d x hx ↦ ?_, fun d y ↦ ?_⟩
  · have hx0 : x = 0 := (hbij d).1 (hx.trans (map_zero _).symm)
    exact ⟨1, by rw [hx0, pow_one, map_zero]⟩
  · obtain ⟨x, hx⟩ := (hbij d).2 y
    exact ⟨0, d, x, by simp [hx]⟩

theorem IsNilKernel.comp {f : A ⟶ B} {g : B ⟶ C} (hf : f.IsNilKernel) (hg : g.IsNilKernel) :
    (f ≫ g).IsNilKernel := by
  rw [isNilKernel_iff_gCupPow] at hf hg ⊢
  intro d x hxgf
  obtain ⟨r, hr⟩ := hg d (f.toLinearMap d x) hxgf
  rw [← f.map_gCupPow] at hr
  obtain ⟨s, hs⟩ := hf (d + d * r) (gCupPow d x r) hr
  rw [← A.isNilpotent_of_iff_exists_gCupPow_eq_zero]
  refine ⟨(r + 1) * (s + 1), ?_⟩
  rw [pow_mul, A.of_pow_succ, A.of_pow_succ, hs, map_zero]

theorem IsFrobeniusSurj.comp {f : A ⟶ B} {g : B ⟶ C}
    (hf : f.IsFrobeniusSurj) (hg : g.IsFrobeniusSurj) :
    (f ≫ g).IsFrobeniusSurj := by
  intro d z
  obtain ⟨k₁, m₁, y, hy⟩ := hg d z
  obtain ⟨k₂, m₂, x, hx⟩ := hf m₁ y
  refine ⟨k₁ + k₂, m₂, x, ?_⟩
  have hgx := congrArg g.toDirectSumAlgHom hx
  rw [g.toDirectSumAlgHom_of, map_pow, g.toDirectSumAlgHom_of, hy, ← pow_mul, ← pow_add] at hgx
  simpa using hgx

/-- Composition of $F$-isomorphisms in `UnstableAlgebraCat p` is an $F$-isomorphism. -/
theorem IsFIso.comp {f : A ⟶ B} {g : B ⟶ C} (hf : f.IsFIso) (hg : g.IsFIso) :
    (f ≫ g).IsFIso :=
  ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

/-- Right cancellation (2-out-of-3) for $F$-isomorphisms at a prime $p$: if `f ≫ g` and `g` are
$F$-isomorphisms, then `f` is an $F$-isomorphism. -/
theorem IsFIso.of_comp_right [hp : Fact p.Prime] {f : A ⟶ B} {g : B ⟶ C}
    (hfg : (f ≫ g).IsFIso) (hg : g.IsFIso) : f.IsFIso := by
  refine ⟨fun d x hx ↦ hfg.1 d x (by simp [hx]), fun d y ↦ ?_⟩
  obtain ⟨k₁, m₁, x₁, hx₁⟩ := hfg.2 d (g.toLinearMap d y)
  have hpk₁ : 1 ≤ p ^ k₁ := Nat.one_le_pow k₁ p hp.out.pos
  let M := d + d * (p ^ k₁ - 1)
  have hpowC : (DirectSum.of C.carrier d (g.toLinearMap d y)) ^ (p ^ k₁) =
      DirectSum.of C.carrier M (g.toLinearMap M (gCupPow d y (p ^ k₁ - 1))) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpk₁, C.of_pow_succ]
    rw [← g.map_gCupPow]
  rw [hpowC] at hx₁
  let xM : A.carrier M := (DirectSum.of A.carrier m₁ x₁) M
  have hgfxM : g.toLinearMap M (f.toLinearMap M xM) =
      g.toLinearMap M (gCupPow d y (p ^ k₁ - 1)) := by
    have hgrade := congrArg (fun w : ⨁ n, C.carrier n ↦ w M) hx₁
    rw [← (f ≫ g).toDirectSumAlgHom_of, (f ≫ g).toDirectSumAlgHom_apply_grade] at hgrade
    simpa [xM] using hgrade
  let w : B.carrier M := gCupPow d y (p ^ k₁ - 1) - f.toLinearMap M xM
  have hgw : g.toLinearMap M w = 0 := by simp [w, hgfxM]
  obtain ⟨N, hN⟩ := hg.1 M w hgw
  have hpoww : (DirectSum.of B.carrier M w) ^ (p ^ N) = 0 := by
    have hlt : N ≤ p ^ N := le_of_lt (Nat.lt_pow_self hp.out.one_lt)
    rw [← Nat.sub_add_cancel hlt, pow_add, hN, mul_zero]
  have hpk₂ : 1 ≤ p ^ N := Nat.one_le_pow N p hp.out.pos
  let x₂ : A.carrier (M + M * (p ^ N - 1)) := gCupPow M xM (p ^ N - 1)
  refine ⟨k₁ + N, M + M * (p ^ N - 1), x₂, ?_⟩
  have hfx₂ : DirectSum.of B.carrier (M + M * (p ^ N - 1)) (f.toLinearMap _ x₂) =
      (DirectSum.of B.carrier M (f.toLinearMap M xM)) ^ (p ^ N) := by
    rw [f.map_gCupPow, ← B.of_pow_succ, Nat.sub_add_cancel hpk₂]
  have hsum : f.toLinearMap M xM + w = gCupPow d y (p ^ k₁ - 1) := add_sub_cancel _ _
  have hfrob := B.of_add_pow_prime_pow M (f.toLinearMap M xM) w N
  rw [hsum, hpoww, add_zero, ← B.of_pow_succ, Nat.sub_add_cancel hpk₁, ← pow_mul,
    ← pow_add] at hfrob
  exact hfx₂.trans hfrob.symm

/-- Left cancellation (2-out-of-3) for $F$-isomorphisms at a prime $p$: if `f ≫ g` and `f` are
$F$-isomorphisms, then `g` is an $F$-isomorphism. -/
theorem IsFIso.of_comp_left [hp : Fact p.Prime] {f : A ⟶ B} {g : B ⟶ C}
    (hfg : (f ≫ g).IsFIso) (hf : f.IsFIso) : g.IsFIso := by
  refine ⟨fun d y hy ↦ ?_, fun d z ↦ ?_⟩
  · obtain ⟨k, m, x, hx⟩ := hf.2 d y
    have hgfx : (f ≫ g).toLinearMap m x = 0 := by
      have hgpow := congrArg g.toDirectSumAlgHom hx
      rw [g.toDirectSumAlgHom_of, map_pow, g.toDirectSumAlgHom_of, hy, map_zero,
        zero_pow (pow_ne_zero k hp.out.ne_zero)] at hgpow
      simpa using congrArg (fun w : ⨁ n, C.carrier n ↦ w m) hgpow
    obtain ⟨N, hN⟩ := hfg.1 m x hgfx
    refine ⟨p ^ k * N, ?_⟩
    rw [pow_mul, ← hx, ← f.toDirectSumAlgHom_of, ← map_pow, hN, map_zero]
  · obtain ⟨k, m, x, hx⟩ := hfg.2 d z
    exact ⟨k, m, f.toLinearMap m x, hx⟩

end UnstableAlgebraHom

/-- Every sub-unstable-algebra inclusion `K.subtype : K.toObj ⟶ A` has nilpotent kernel. -/
theorem SubUnstableAlgebra.isNilKernel_subtype {p : ℕ} {A : UnstableAlgebraCat.{u} p}
    (K : SubUnstableAlgebra p A) : K.subtype.IsNilKernel := by
  intro d x hx
  have hx0 : x = 0 := Subtype.ext hx
  exact ⟨1, by rw [hx0, pow_one, map_zero]⟩

/-- For $p \ge 1$, a sub-unstable-algebra inclusion `K.subtype : K.toObj ⟶ A` is an $F$-isomorphism
if and only if every homogeneous `y : A.carrier d` has some iterated $p^k$-th cup power in `K`. -/
theorem SubUnstableAlgebra.isFIso_subtype_iff {p : ℕ} (hp : 1 ≤ p)
    {A : UnstableAlgebraCat.{u} p} (K : SubUnstableAlgebra p A) :
    K.subtype.IsFIso ↔
      ∀ (d : ℕ) (y : A.carrier d),
        ∃ k : ℕ, gCupPow d y (p ^ k - 1) ∈ K.submodule (d + d * (p ^ k - 1)) := by
  rw [UnstableAlgebraHom.isFIso_iff, and_iff_right K.isNilKernel_subtype,
    UnstableAlgebraHom.isFrobeniusSurj_iff_gCupPow hp]
  refine ⟨fun h d y ↦ ?_, fun h d y ↦ ?_⟩
  · obtain ⟨k, x, hx⟩ := h d y
    exact ⟨k, hx ▸ x.2⟩
  · obtain ⟨k, hk⟩ := h d y
    exact ⟨k, ⟨gCupPow d y (p ^ k - 1), hk⟩, rfl⟩

namespace UnstableAlgebraCat

/-- An unstable Steenrod algebra `A` is nilpotent if every positive-degree homogeneous element is
nilpotent in `⨁ n, A.carrier n`. -/
def IsNilpotent {p : ℕ} (A : UnstableAlgebraCat.{u} p) : Prop :=
  ∀ ⦃d : ℕ⦄, 0 < d → ∀ x : A.carrier d, _root_.IsNilpotent (DirectSum.of A.carrier d x)

@[grind =]
lemma isNilpotent_iff {p : ℕ} (A : UnstableAlgebraCat.{u} p) :
    A.IsNilpotent ↔
      ∀ ⦃d : ℕ⦄, 0 < d → ∀ x : A.carrier d, _root_.IsNilpotent (DirectSum.of A.carrier d x) :=
  Iff.rfl

/-- An unstable Steenrod algebra `A` is nilclosed if precomposition along every $F$-isomorphism
`f : B ⟶ C` induces a bijection `(C ⟶ A) → (B ⟶ A)`. -/
def IsNilClosed {p : ℕ} (A : UnstableAlgebraCat.{u} p) : Prop :=
  ∀ ⦃B C : UnstableAlgebraCat.{u} p⦄ (f : B ⟶ C), f.IsFIso →
    Function.Bijective (fun φ : C ⟶ A ↦ f ≫ φ)

@[grind =]
lemma isNilClosed_iff {p : ℕ} (A : UnstableAlgebraCat.{u} p) :
    A.IsNilClosed ↔ ∀ ⦃B C : UnstableAlgebraCat.{u} p⦄ (f : B ⟶ C), f.IsFIso →
      Function.Bijective (fun φ : C ⟶ A ↦ f ≫ φ) := Iff.rfl

/-- Precomposition equivalence `(C ⟶ A) ≃ (B ⟶ A)` induced by an $F$-isomorphism `f : B ⟶ C` into
a nilclosed unstable algebra `A`. -/
noncomputable def IsNilClosed.precompEquiv {p : ℕ} {A B C : UnstableAlgebraCat.{u} p}
    (hA : A.IsNilClosed) {f : B ⟶ C} (hf : f.IsFIso) :
    (C ⟶ A) ≃ (B ⟶ A) :=
  Equiv.ofBijective (fun φ ↦ f ≫ φ) (hA f hf)

@[simp, grind =]
lemma IsNilClosed.precompEquiv_apply {p : ℕ} {A B C : UnstableAlgebraCat.{u} p}
    (hA : A.IsNilClosed) {f : B ⟶ C} (hf : f.IsFIso) (φ : C ⟶ A) :
    hA.precompEquiv hf φ = f ≫ φ := rfl

end UnstableAlgebraCat

/-- Every $F$-isomorphism between nilclosed unstable Steenrod algebras is an isomorphism. -/
theorem UnstableAlgebraHom.isIso_of_isFIso_of_isNilClosed {p : ℕ}
    {B C : UnstableAlgebraCat.{u} p} {f : B ⟶ C}
    (hf : f.IsFIso) (hB : B.IsNilClosed) (hC : C.IsNilClosed) :
    IsIso f := by
  obtain ⟨r, hr⟩ := (hB f hf).2 (𝟙 B)
  dsimp only at hr
  have hcomp : f ≫ (r ≫ f) = f ≫ 𝟙 C := by
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  exact ⟨⟨r, hr, (hC f hf).1 hcomp⟩⟩

end FIsomorphismsAndNilclosed

/-! ### Part 2: Profinite Hom Presheaves, HLS Duality, and Rank Filtration α⟨n⟩ -/

section HlsDualityAndRankFiltration

universe v u

/-- Discrete profinite Hom presheaf sending `X : (FGModuleCat (ZMod p))ᵒᵖ` to the finite discrete
profinite space `(K ⟶ H.obj X)` associated to a classifying-space cohomology functor `H`. -/
def profiniteHomPresheaf {p : ℕ}
    (H : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ UnstableAlgebraCat.{u} p)
    (K : UnstableAlgebraCat.{u} p)
    [∀ X : (FGModuleCat.{v} (ZMod p))ᵒᵖ, Finite (K ⟶ H.obj X)] :
    (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ Profinite.{u} where
  obj X := discreteFiniteProfinite (K ⟶ H.obj X)
  map φ := discreteFiniteProfiniteHom fun ψ ↦ ψ ≫ H.map φ
  map_id X := by
    rw [H.map_id]
    ext ψ
    exact Category.comp_id ψ
  map_comp φ₁ φ₂ := by
    rw [H.map_comp]
    ext ψ
    exact (Category.assoc ψ (H.map φ₁) (H.map φ₂)).symm

@[grind =]
lemma profiniteHomPresheaf_obj {p : ℕ}
    (H : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ UnstableAlgebraCat.{u} p)
    (K : UnstableAlgebraCat.{u} p)
    [∀ X : (FGModuleCat.{v} (ZMod p))ᵒᵖ, Finite (K ⟶ H.obj X)]
    (X : (FGModuleCat.{v} (ZMod p))ᵒᵖ) :
    (profiniteHomPresheaf H K).obj X = discreteFiniteProfinite (K ⟶ H.obj X) := rfl

/-- Contravariant functoriality of `profiniteHomPresheaf H` in `K : UnstableAlgebraCat p`. -/
def profiniteHomPresheafMap {p : ℕ}
    (H : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ UnstableAlgebraCat.{u} p)
    {K₁ K₂ : UnstableAlgebraCat.{u} p}
    [∀ X : (FGModuleCat.{v} (ZMod p))ᵒᵖ, Finite (K₁ ⟶ H.obj X)]
    [∀ X : (FGModuleCat.{v} (ZMod p))ᵒᵖ, Finite (K₂ ⟶ H.obj X)]
    (f : K₁ ⟶ K₂) :
    profiniteHomPresheaf H K₂ ⟶ profiniteHomPresheaf H K₁ where
  app X := discreteFiniteProfiniteHom fun ψ : K₂ ⟶ H.obj X ↦ f ≫ ψ
  naturality _ _ φ := by
    ext ψ
    exact (Category.assoc f ψ (H.map φ)).symm

@[simp, grind =]
lemma profiniteHomPresheafMap_app_apply {p : ℕ}
    (H : (FGModuleCat.{v} (ZMod p))ᵒᵖ ⥤ UnstableAlgebraCat.{u} p)
    {K₁ K₂ : UnstableAlgebraCat.{u} p}
    [∀ X : (FGModuleCat.{v} (ZMod p))ᵒᵖ, Finite (K₁ ⟶ H.obj X)]
    [∀ X : (FGModuleCat.{v} (ZMod p))ᵒᵖ, Finite (K₂ ⟶ H.obj X)]
    (f : K₁ ⟶ K₂) (X : (FGModuleCat.{v} (ZMod p))ᵒᵖ)
    (ψ : K₂ ⟶ H.obj X) :
    (profiniteHomPresheafMap H f).app X ψ = f ≫ ψ := rfl

section AlphaRankFiltration

variable {p : ℕ} [Fact p.Prime]

/-- standard Lean axioms Henn–Lannes–Schwartz dual adjunction predicate on functors
`g : (UnstableAlgebraCat p)ᵒᵖ ⥤ (analyticProfinitePresheafProp (ZMod p)).FullSubcategory` and
`inv : (analyticProfinitePresheafProp (ZMod p)).FullSubcategory ⥤ (UnstableAlgebraCat p)ᵒᵖ`:
there exists an adjunction `inv ⊣ g` with invertible unit `𝟭 _ ≅ inv ⋙ g` whose opposite counit
gives an $F$-isomorphism `K ⟶ (inv.obj (g.obj (op K))).unop` for every `K`, such that `g` sends
$F$-isomorphisms to isomorphisms, `g` sends monomorphisms to profinite-presheaf epimorphisms, and
`inv` sends profinite-presheaf epimorphisms to monomorphisms. -/
def IsHlsDualAdjunction
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ) : Prop :=
  ∃ adj : inv ⊣ g,
    IsIso adj.unit ∧
    (∀ K : UnstableAlgebraCat.{u} p, (adj.counit.app (op K)).unop.IsFIso) ∧
    (∀ ⦃K₁ K₂ : UnstableAlgebraCat.{u} p⦄ (f : K₁ ⟶ K₂),
      f.IsFIso → IsIso (g.map f.op)) ∧
    (∀ ⦃K₁ K₂ : UnstableAlgebraCat.{u} p⦄ (f : K₁ ⟶ K₂),
      Mono f → Epi (g.map f.op).hom) ∧
    (∀ ⦃G₁ G₂ : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory⦄
      (q : G₁ ⟶ G₂), Epi q.hom → Mono (inv.map q).unop)

@[grind =]
lemma isHlsDualAdjunction_iff
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ) :
    IsHlsDualAdjunction g inv ↔
      ∃ adj : inv ⊣ g,
        IsIso adj.unit ∧
        (∀ K : UnstableAlgebraCat.{u} p, (adj.counit.app (op K)).unop.IsFIso) ∧
        (∀ ⦃K₁ K₂ : UnstableAlgebraCat.{u} p⦄ (f : K₁ ⟶ K₂),
          f.IsFIso → IsIso (g.map f.op)) ∧
        (∀ ⦃K₁ K₂ : UnstableAlgebraCat.{u} p⦄ (f : K₁ ⟶ K₂),
          Mono f → Epi (g.map f.op).hom) ∧
        (∀ ⦃G₁ G₂ : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory⦄
          (q : G₁ ⟶ G₂), Epi q.hom → Mono (inv.map q).unop) := Iff.rfl

namespace IsHlsDualAdjunction

variable {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
    (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
  {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
    (UnstableAlgebraCat.{u} p)ᵒᵖ}

/-- Chosen adjunction `inv ⊣ g` witnessing `IsHlsDualAdjunction g inv`. -/
noncomputable def adj (h : IsHlsDualAdjunction g inv) : inv ⊣ g := h.choose

theorem isIso_adj_unit (h : IsHlsDualAdjunction g inv) : IsIso h.adj.unit := h.choose_spec.1

/-- Canonical natural isomorphism `inv ⋙ g ≅ 𝟭 _` ($g(\mathrm{inv}(G)) \cong G$). -/
noncomputable def counitIso (h : IsHlsDualAdjunction g inv) :
    inv ⋙ g ≅ 𝟭 (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory :=
  have := h.isIso_adj_unit
  (asIso h.adj.unit).symm

/-- Canonical nil-localization unit `𝟭 (UnstableAlgebraCat p) ⟶ (g ⋙ inv).unop`. -/
noncomputable def unit (h : IsHlsDualAdjunction g inv) :
    𝟭 (UnstableAlgebraCat.{u} p) ⟶ (g ⋙ inv).unop :=
  NatTrans.unop h.adj.counit

theorem isFIso_unit_app (h : IsHlsDualAdjunction g inv) (K : UnstableAlgebraCat.{u} p) :
    (h.unit.app K).IsFIso := h.choose_spec.2.1 K

theorem isIso_map_of_isFIso (h : IsHlsDualAdjunction g inv)
    {K₁ K₂ : UnstableAlgebraCat.{u} p} {f : K₁ ⟶ K₂} (hf : f.IsFIso) :
    IsIso (g.map f.op) := h.choose_spec.2.2.1 f hf

theorem epi_map_of_mono (h : IsHlsDualAdjunction g inv)
    {K₁ K₂ : UnstableAlgebraCat.{u} p} (f : K₁ ⟶ K₂) [Mono f] :
    Epi (g.map f.op).hom := h.choose_spec.2.2.2.1 f inferInstance

theorem mono_map_of_epi (h : IsHlsDualAdjunction g inv)
    {G₁ G₂ : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    (q : G₁ ⟶ G₂) [Epi q.hom] :
    Mono (inv.map q).unop := h.choose_spec.2.2.2.2 q inferInstance

/-- Every object `(inv.obj G).unop` in the image of `inv` is a nilclosed unstable algebra. -/
theorem isNilClosed_inv_obj (h : IsHlsDualAdjunction g inv)
    (G : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory) :
    (inv.obj G).unop.IsNilClosed := by
  intro B C f hf
  have : IsIso (g.map f.op) := h.isIso_map_of_isFIso hf
  let E : ∀ X : UnstableAlgebraCat.{u} p, (X ⟶ (inv.obj G).unop) ≃ (G ⟶ g.obj (op X)) :=
    fun X ↦ (opEquiv (inv.obj G) (op X)).symm.trans (h.adj.homEquiv G (op X))
  have hcomm : ∀ φ : C ⟶ (inv.obj G).unop, E B (f ≫ φ) = E C φ ≫ g.map f.op := by
    intro φ
    simp only [E, Equiv.trans_apply]
    exact h.adj.homEquiv_naturality_right φ.op f.op
  refine ⟨fun φ₁ φ₂ hφ ↦ ?_, fun ψ ↦ ?_⟩
  · dsimp only at hφ
    apply (E C).injective
    apply (cancel_mono (g.map f.op)).mp
    rw [← hcomm, ← hcomm, hφ]
  · refine ⟨(E C).symm (E B ψ ≫ CategoryTheory.inv (g.map f.op)), ?_⟩
    apply (E B).injective
    rw [hcomm, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Under `IsHlsDualAdjunction g inv`, `g` both preserves and reflects $F$-isomorphisms. -/
theorem isIso_map_iff_isFIso (h : IsHlsDualAdjunction g inv)
    {K₁ K₂ : UnstableAlgebraCat.{u} p} (f : K₁ ⟶ K₂) :
    IsIso (g.map f.op) ↔ f.IsFIso := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ h.isIso_map_of_isFIso hf⟩
  have hnat := h.unit.naturality f
  simp only [Functor.id_obj, Functor.id_map] at hnat
  have : IsIso ((g ⋙ inv).unop.map f) := by
    change IsIso (inv.map (g.map f.op)).unop
    infer_instance
  have hRHS : (h.unit.app K₁ ≫ (g ⋙ inv).unop.map f).IsFIso :=
    (h.isFIso_unit_app K₁).comp (UnstableAlgebraHom.IsFIso.of_isIso _)
  rw [← hnat] at hRHS
  exact UnstableAlgebraHom.IsFIso.of_comp_right hRHS (h.isFIso_unit_app K₂)

end IsHlsDualAdjunction

/-- Algebraic rank-filtration endofunctor $\alpha\langle n\rangle : \mathcal{K}_p \to \mathcal{K}_p$
defined as `(g ⋙ rankAnalyticProfinitePresheafQuotient (ZMod p) n ⋙ inv).unop`. -/
def alphaRankQuotient
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ)
    (n : ℕ∞) :
    UnstableAlgebraCat.{u} p ⥤ UnstableAlgebraCat.{u} p :=
  (g ⋙ rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n ⋙ inv).unop

lemma alphaRankQuotient_def
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ)
    (n : ℕ∞) :
    alphaRankQuotient g inv n =
      (g ⋙ rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n ⋙ inv).unop := rfl

@[simp, grind =]
lemma alphaRankQuotient_obj
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ)
    (n : ℕ∞) (K : UnstableAlgebraCat.{u} p) :
    (alphaRankQuotient g inv n).obj K =
      (inv.obj ((rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n).obj
        (g.obj (op K)))).unop := rfl

@[simp, grind =]
lemma alphaRankQuotient_map
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ)
    (n : ℕ∞) {K₁ K₂ : UnstableAlgebraCat.{u} p} (f : K₁ ⟶ K₂) :
    (alphaRankQuotient g inv n).map f =
      (inv.map ((rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n).map
        (g.map f.op))).unop := rfl

/-- Natural isomorphism `(g ⋙ inv).unop ≅ alphaRankQuotient g inv ⊤` induced by
`rankAnalyticProfinitePresheafQuotientTopIso (ZMod p)`. -/
noncomputable def alphaRankQuotientTopIso
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ) :
    (g ⋙ inv).unop ≅ alphaRankQuotient g inv ⊤ :=
  NatIso.unop
    (Functor.isoWhiskerLeft g
      (Functor.isoWhiskerRight
        (rankAnalyticProfinitePresheafQuotientTopIso.{u, 0} (ZMod p)).symm inv))

/-- Canonical top unit `𝟭 (UnstableAlgebraCat p) ⟶ alphaRankQuotient g inv ⊤` identifying
$\alpha\langle\top\rangle$ with nilclosure. -/
noncomputable def IsHlsDualAdjunction.alphaTopUnit
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) :
    𝟭 (UnstableAlgebraCat.{u} p) ⟶ alphaRankQuotient g inv ⊤ :=
  h.unit ≫ (alphaRankQuotientTopIso g inv).hom

/-- Canonical filtration transition `alphaRankQuotient g inv m ⟶ alphaRankQuotient g inv n` for
$m \le n$ in $\mathbb{N}_\infty$. -/
def alphaRankQuotientTransition
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ)
    {m n : ℕ∞} (hle : m ≤ n) :
    alphaRankQuotient g inv m ⟶ alphaRankQuotient g inv n :=
  NatTrans.unop
    (Functor.whiskerLeft g
      (Functor.whiskerRight
        (rankAnalyticProfinitePresheafQuotientTransition.{u, 0} (ZMod p) hle) inv))

@[simp, grind =]
lemma alphaRankQuotientTransition_app
    (g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory)
    (inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ)
    {m n : ℕ∞} (hle : m ≤ n) (K : UnstableAlgebraCat.{u} p) :
    (alphaRankQuotientTransition g inv hle).app K =
      (inv.map ((rankAnalyticProfinitePresheafQuotientTransition.{u, 0} (ZMod p) hle).app
        (g.obj (op K)))).unop := rfl

/-- Adjoint bijection `(K ⟶ α⟨n⟩ L) ≃ (β⟨n⟩ (g L) ⟶ g K)` under `IsHlsDualAdjunction g inv`. -/
noncomputable def IsHlsDualAdjunction.homAlphaRankQuotientEquiv
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) (n : ℕ∞) (K L : UnstableAlgebraCat.{u} p) :
    (K ⟶ (alphaRankQuotient g inv n).obj L) ≃
      ((rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n).obj (g.obj (op L)) ⟶
        g.obj (op K)) :=
  (opEquiv (inv.obj ((rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n).obj
    (g.obj (op L)))) (op K)).symm.trans
    (h.adj.homEquiv _ (op K))

/-- Every rank-filtration object `(alphaRankQuotient g inv n).obj K` is nilclosed. -/
theorem isNilClosed_alphaRankQuotient_obj
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) (n : ℕ∞) (K : UnstableAlgebraCat.{u} p) :
    ((alphaRankQuotient g inv n).obj K).IsNilClosed :=
  h.isNilClosed_inv_obj _

/-- At $n = \top$, the canonical unit $K \to \alpha\langle\top\rangle K$ is an $F$-isomorphism and
$\alpha\langle\top\rangle K$ is nilclosed. -/
theorem alphaRankQuotient_top_isFIso
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) (K : UnstableAlgebraCat.{u} p) :
    (h.alphaTopUnit.app K).IsFIso ∧ ((alphaRankQuotient g inv ⊤).obj K).IsNilClosed :=
  ⟨(h.isFIso_unit_app K).comp
      (UnstableAlgebraHom.IsFIso.of_isIso ((alphaRankQuotientTopIso g inv).hom.app K)),
    isNilClosed_alphaRankQuotient_obj h ⊤ K⟩

/-- For $m \le n$ in $\mathbb{N}_\infty$, the canonical transition
$\alpha\langle m\rangle K \to \alpha\langle n\rangle K$ is a monomorphism in
`UnstableAlgebraCat p`. -/
theorem alphaRankQuotient_mono_of_le
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) {m n : ℕ∞} (hle : m ≤ n)
    (K : UnstableAlgebraCat.{u} p) :
    Mono ((alphaRankQuotientTransition g inv hle).app K) := by
  rw [alphaRankQuotientTransition_app]
  have : Epi (((rankAnalyticProfinitePresheafQuotientTransition.{u, 0} (ZMod p) hle).app
      (g.obj (op K))).hom) := by
    rw [rankAnalyticProfinitePresheafQuotientTransition_app_hom]
    exact instEpiRankProfinitePresheafQuotientTransitionApp (ZMod p) hle (g.obj (op K)).obj
  exact h.mono_map_of_epi _

/-- For every $n \in \mathbb{N}_\infty$, `alphaRankQuotient g inv n` preserves monomorphisms in
`UnstableAlgebraCat p`. -/
theorem alphaRankQuotient_preserves_mono
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) (n : ℕ∞) :
    (alphaRankQuotient g inv n).PreservesMonomorphisms where
  preserves {_ _} f _ := by
    rw [alphaRankQuotient_map]
    have : Epi (g.map f.op).hom := h.epi_map_of_mono f
    have : Epi (((rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n).map
        (g.map f.op)).hom) := by
      rw [rankAnalyticProfinitePresheafQuotient_map_hom]
      have := instPreservesEpimorphismsRankProfinitePresheafQuotient.{u, 0} (ZMod p) n
      exact Functor.map_epi (rankProfinitePresheafQuotient (ZMod p) n) (g.map f.op).hom
    exact h.mono_map_of_epi _

/-- Bounded transcendence degree preservation: if `(g.obj (op K)).obj` lies in the essential image
of `boundedRankInduction (ZMod p) d`, then `(g.obj (op ((alphaRankQuotient g inv n).obj K))).obj`
also lies in the essential image of `boundedRankInduction (ZMod p) d` for all $n \in
\mathbb{N}_\infty$. -/
theorem mem_essImage_boundedRankInduction_alphaRankQuotient
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    (h : IsHlsDualAdjunction g inv) {d : ℕ} (n : ℕ∞) {K : UnstableAlgebraCat.{u} p}
    (hK : (boundedRankInduction.{u, 0} (ZMod p) d).essImage (g.obj (op K)).obj) :
    (boundedRankInduction.{u, 0} (ZMod p) d).essImage
      (g.obj (op ((alphaRankQuotient g inv n).obj K))).obj := by
  let Gn := (rankAnalyticProfinitePresheafQuotient.{u, 0} (ZMod p) n).obj (g.obj (op K))
  have hGn : (boundedRankInduction.{u, 0} (ZMod p) d).essImage Gn.obj :=
    mem_essImage_boundedRankInduction_rankQuotient.{u, 0} (ZMod p) n hK
  let e : Gn.obj ≅ (g.obj (op ((alphaRankQuotient g inv n).obj K))).obj :=
    (analyticProfinitePresheafProp.{u, 0} (ZMod p)).ι.mapIso (h.counitIso.app Gn).symm
  exact Functor.essImage.ofIso e hGn

/-- Bounded transcendence degree stabilization: if `(g.obj (op K)).obj` lies in the essential image
of `boundedRankInduction (ZMod p) d` and $(d : \mathbb{N}_\infty) \le n$, then the canonical
transition $\alpha\langle n\rangle K \to \alpha\langle\top\rangle K$ is an isomorphism in
`UnstableAlgebraCat p`. -/
theorem isIso_alphaRankQuotientTransition_top_of_le
    {g : (UnstableAlgebraCat.{u} p)ᵒᵖ ⥤
      (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory}
    {inv : (analyticProfinitePresheafProp.{u, 0} (ZMod p)).FullSubcategory ⥤
      (UnstableAlgebraCat.{u} p)ᵒᵖ}
    {d : ℕ} {n : ℕ∞} (hdn : (d : ℕ∞) ≤ n) {K : UnstableAlgebraCat.{u} p}
    (hK : (boundedRankInduction.{u, 0} (ZMod p) d).essImage (g.obj (op K)).obj) :
    IsIso ((alphaRankQuotientTransition g inv (le_top : n ≤ ⊤)).app K) := by
  rw [alphaRankQuotientTransition_app]
  have : IsIso ((boundedRankAdjunction.{u, 0} (ZMod p) d).counit.app (g.obj (op K)).obj) :=
    (mem_essImage_boundedRankInduction_iff_isIso_counit.{u, 0} (ZMod p) d _).mp hK
  have hpi : IsIso ((rankProfinitePresheafQuotientPi.{u, 0} (ZMod p) n).app (g.obj (op K)).obj) :=
    isIso_rankProfinitePresheafQuotientPi_of_isIso_counit.{u, 0} (ZMod p) hdn
  let e := (rankProfinitePresheafQuotientTopIso.{u, 0} (ZMod p)).app (g.obj (op K)).obj
  have hfac : e.hom ≫
      (rankProfinitePresheafQuotientTransition.{u, 0} (ZMod p) (le_top : n ≤ ⊤)).app
        (g.obj (op K)).obj =
      (rankProfinitePresheafQuotientPi.{u, 0} (ZMod p) n).app (g.obj (op K)).obj :=
    NatTrans.congr_app
      (rankProfinitePresheafQuotientPi_comp_transition.{u, 0} (ZMod p) (le_top : n ≤ ⊤))
      (g.obj (op K)).obj
  let τ := (rankAnalyticProfinitePresheafQuotientTransition.{u, 0} (ZMod p) (le_top : n ≤ ⊤)).app
    (g.obj (op K))
  have hτ : IsIso τ.hom := by
    rw [rankAnalyticProfinitePresheafQuotientTransition_app_hom, ← e.inv_comp_eq.mpr hfac.symm]
    exact IsIso.comp_isIso' e.isIso_inv hpi
  have : IsIso τ :=
    ⟨⟨ObjectProperty.homMk (CategoryTheory.inv τ.hom),
      InducedCategory.hom_ext (IsIso.hom_inv_id τ.hom),
      InducedCategory.hom_ext (IsIso.inv_hom_id τ.hom)⟩⟩
  change IsIso (inv.map τ).unop
  infer_instance

end AlphaRankFiltration

end HlsDualityAndRankFiltration

/-! ### Part 3: Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

universe u

/-- Positive `[Nontrivial]` witness: `groundUnstableAlgebra p` is nilpotent for every prime $p$. -/
theorem isNilpotent_groundUnstableAlgebra (p : ℕ) [Fact p.Prime] :
    (groundUnstableAlgebra.{u} p).IsNilpotent := by
  intro d hd x
  have hx : x = 0 := (GroundUnstableCarrier.subsingleton_of_pos hd).elim x 0
  exact ⟨1, by rw [hx, pow_one, map_zero]⟩

/-- Negative `[Nontrivial]` witness: `UnstableAlgebraCat.classifyingCohomology p` is nontrivial in
every degree and is not nilpotent for any prime $p$. -/
theorem not_isNilpotent_classifyingCohomology (p : ℕ) [hp : Fact p.Prime] :
    ¬ (UnstableAlgebraCat.classifyingCohomology p).IsNilpotent := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  intro hnil
  obtain ⟨r, hr⟩ :=
    ((UnstableAlgebraCat.classifyingCohomology p).isNilpotent_of_iff_exists_gCupPow_eq_zero
      2 (ClassifyingCohomology.ofZMod p 2 1)).mp
      (hnil (by decide : 0 < 2) (ClassifyingCohomology.ofZMod p 2 1))
  have hz := congrArg (ClassifyingCohomology.toZMod p (2 + 2 * r)) hr
  rw [map_zero] at hz
  change ClassifyingCohomology.toZMod p (2 * 1 + (2 * 1) * r)
    (gCupPow (2 * 1) (ClassifyingCohomology.ofZMod p 2 1) r) = 0 at hz
  rw [ClassifyingCohomology.toZMod_gCupPow_two_mul p] at hz
  simp at hz

/-- The inclusion `(evenSubUnstableAlgebra p).subtype` is an $F$-isomorphism for every prime $p$. -/
theorem isFIso_subtype_evenSubUnstableAlgebra (p : ℕ) [hp : Fact p.Prime] :
    (evenSubUnstableAlgebra p).subtype.IsFIso := by
  rw [(evenSubUnstableAlgebra p).isFIso_subtype_iff hp.out.pos]
  intro d y
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    simp only [Nat.sub_self, mul_zero, add_zero, evenSubUnstableAlgebra_submodule, hd,
      ↓reduceIte, Submodule.mem_top]
  · refine ⟨1, ?_⟩
    rw [pow_one]
    obtain ⟨t, ht⟩ : ∃ t, p - 1 = t + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
    rw [ht]
    have hzero : ∀ r : ℕ, gCupPow d y (r + 1) = 0 := by
      intro r
      induction r with
      | zero =>
        rw [gCupPow_succ, gCupPow_zero, ← gradedCastAddEquiv_apply]
        exact (gradedCastAddEquiv (cupPowDegree_eq d 0)).map_eq_zero_iff.mpr
          (ClassifyingCohomology.gMulHom_of_odd p d d ⟨hd, hd⟩ y y)
      | succ r ih =>
        rw [gCupPow_succ, ih, map_zero, AddMonoidHom.zero_apply,
          ← gradedCastAddEquiv_apply, map_zero]
    rw [hzero t]
    exact Submodule.zero_mem _

/-- Sharpness witness: `(evenSubUnstableAlgebra p).toObj` is not nilclosed for any prime $p$. -/
theorem not_isNilClosed_evenSubUnstableAlgebra (p : ℕ) [hp : Fact p.Prime] :
    ¬ (evenSubUnstableAlgebra p).toObj.IsNilClosed := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  intro hnil
  obtain ⟨r, hr⟩ := (hnil (evenSubUnstableAlgebra p).subtype
    (isFIso_subtype_evenSubUnstableAlgebra p)).2 (𝟙 _)
  dsimp only at hr
  let u : (UnstableAlgebraCat.classifyingCohomology p).carrier 1 :=
    ClassifyingCohomology.ofZMod p 1 1
  have hr1 : r.toLinearMap 1 u = 0 := by
    apply Subtype.ext
    have hmem : (r.toLinearMap 1 u).1 ∈ (evenSubUnstableAlgebra p).submodule 1 :=
      (r.toLinearMap 1 u).2
    simp only [evenSubUnstableAlgebra_submodule, (by decide : 1 % 2 ≠ 0), ↓reduceIte,
      Submodule.mem_bot] at hmem
    exact hmem
  have hb := r.map_bockstein 1 u
  rw [hr1, map_zero] at hb
  have hval : (r.toLinearMap 2 (bockstein (p := p) 1 u)).1 = 0 := congrArg Subtype.val hb
  have hub : bockstein (p := p) 1 u = ClassifyingCohomology.ofZMod p 2 1 := by
    apply ClassifyingCohomology.ext
    simp [u, ClassifyingCohomology.toZMod_bockstein]
  let v2 : (evenSubUnstableAlgebra p).toObj.carrier 2 :=
    ⟨ClassifyingCohomology.ofZMod p 2 1, by simp [evenSubUnstableAlgebra_submodule]⟩
  have hret : (r.toLinearMap 2 v2.1).1 = v2.1 :=
    congrArg (fun φ : (evenSubUnstableAlgebra p).toObj ⟶ (evenSubUnstableAlgebra p).toObj ↦
      (φ.toLinearMap 2 v2).1) hr
  rw [hub] at hval
  have hz := congrArg (ClassifyingCohomology.toZMod p 2) (hret.symm.trans hval)
  simp [v2] at hz

end NonVacuityWitnesses

end AlgebraicTopology
