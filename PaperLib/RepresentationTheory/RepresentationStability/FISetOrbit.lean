module

public import PaperLib.RepresentationTheory.RepresentationStability.FISet
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin

/-!
# $\mathfrak{S}_n$-Orbits, Structural Stabilization, Noetherianity, and Cardinality Polynomiality

Orbit theory and tail-structure theorems for finitely generated $\mathrm{FI}$-sets:
Ramos–Speyer–White Theorem A, Noetherianity of `FISubset`, eventual injectivity, cardinality
polynomiality, low-degree ($d \le 2$) classifications, and concrete witnesses.

## Main declarations

* `FISet.orbitType`, `FISet.orbitMk`, `FISet.orbitCount`, `FISet.orbitMap`, `FISet.orbitStepMap`:
  degreewise $\mathfrak{S}_n$-orbits and functorial orbit transition maps.
* `FISet.exists_orbitCount_eventually_const`, `FISet.orbitMap_bijective_of_orbitCount_const`:
  eventual stabilization and bijectivity of orbit transition maps.
* `FISet.orbitComponent`, `FISet.orbitDecompositionTailIso`: tail decomposition into single-orbit
  components.
* `FISet.exists_tailIsoFrom_sigma_quotientTuple_le`, `FISet.exists_tailIsoFrom_sigma_quotientTuple`:
  Ramos–Speyer–White Theorem A (tail isomorphism to a finite disjoint union of
  `quotientTuple (d i) (H i)` with `d i ≤ g`).
* `FISubset.isFinitelyGenerated`, `FISet.exists_stabilizes_of_monotone`,
  `FISet.wellFoundedGT_fisubset`, `FISet.IsFinitelyGenerated.isEventuallyInjective`:
  Noetherianity and eventual injectivity.
* `FISet.quotientTupleCardPoly`, `FISet.natCard_quotientTuple_cast_eq_eval`,
  `FISet.existsUnique_card_polynomial_of_isFinitelyGenerated`, `FISet.cardPoly`,
  `FISet.cardPoly_eq_sum_quotientTupleCardPoly`, `FISet.cardPoly_natDegree_eq_sup`,
  `FISet.cardPoly_natDegree_le_iff_forall_le`: cardinality polynomiality and degree bounds.
* `FISet.quotientTupleBotIso`, `FISet.quotientTupleTopIso`, `FISet.quotientTupleZeroIso`,
  `FISet.quotientTupleOneIso`, `FISet.subgroup_perm_fin_two_eq_bot_or_top`,
  `FISet.exists_tailIsoFrom_linear`, `FISet.exists_tailIsoFrom_quadratic`: low-degree
  classifications ($d \le 1$ and $d \le 2$).
* `FISet.cardPoly_fin`, `FISet.cardPoly_orderedTuple_two`, `FISet.cardPoly_powersetCard_two`,
  `FISet.cardPoly_collapseAt`, `FISet.orbitCount_collapseAt_self_and_succ`,
  `FISet.not_exists_card_polynomial_powerset`: concrete witnesses.
-/

@[expose] public section

universe u v w

open Polynomial

namespace FISet

/-! ### $\mathfrak{S}_n$-Orbits and Transition Maps -/

section Orbits
variable (X : FISet.{u})

/-- The type of $\mathfrak{S}_n$-orbits on degree $n$ of an $\mathrm{FI}$-set $X$. -/
def orbitType (n : ℕ) : Type u :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (X.obj n))

lemma orbitType_def (n : ℕ) :
    X.orbitType n = Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (X.obj n)) := rfl

/-- The canonical projection $X_n \to X_n / \mathfrak{S}_n$. -/
def orbitMk {n : ℕ} (x : X.obj n) : X.orbitType n :=
  Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (X.obj n)) x

lemma orbitMk_def {n : ℕ} (x : X.obj n) :
    X.orbitMk x = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (X.obj n)) x := rfl

lemma orbitMk_eq_iff {n : ℕ} {x y : X.obj n} :
    X.orbitMk x = X.orbitMk y ↔ ∃ σ : Equiv.Perm (Fin n), σ • x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ Quotient.sound ⟨σ⁻¹, show σ⁻¹ • y = x by
    rw [← hσ, inv_smul_smul]⟩⟩
  obtain ⟨σ, hσ⟩ := Quotient.exact (s := MulAction.orbitRel (Equiv.Perm (Fin n)) (X.obj n)) h
  exact ⟨σ⁻¹, by change σ • y = x at hσ; rw [← hσ, inv_smul_smul]⟩

@[simp, grind =] lemma orbitMk_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X.obj n) :
    X.orbitMk (σ • x) = X.orbitMk x := X.orbitMk_eq_iff.mpr ⟨σ⁻¹, inv_smul_smul σ x⟩

lemma orbitMk_surjective (n : ℕ) : Function.Surjective (X.orbitMk (n := n)) :=
  Quotient.mk_surjective

lemma finite_orbitType (n : ℕ) [Finite (X.obj n)] : Finite (X.orbitType n) :=
  Finite.of_surjective X.orbitMk (X.orbitMk_surjective n)

/-- The number of $\mathfrak{S}_n$-orbits in degree $n$ of $X$. -/
noncomputable def orbitCount (n : ℕ) : ℕ := Nat.card (X.orbitType n)

lemma orbitCount_def (n : ℕ) : X.orbitCount n = Nat.card (X.orbitType n) := rfl

/-- The canonical transition map on orbits $X_m / \mathfrak{S}_m \to X_n / \mathfrak{S}_n$
induced by `X.castLEMap h` for $m \le n$. -/
def orbitMap {m n : ℕ} (h : m ≤ n) : X.orbitType m → X.orbitType n :=
  Quotient.lift (fun x ↦ X.orbitMk (X.castLEMap h x)) fun x _ hxy ↦ by
    obtain ⟨σ, hσ⟩ := X.orbitMk_eq_iff.mp
      (Quotient.sound (s := MulAction.orbitRel (Equiv.Perm (Fin m)) (X.obj m)) hxy)
    subst hσ
    obtain ⟨_, hτ⟩ := X.exists_perm_smul_castLEMap (σ.toEmbedding.trans (Fin.castLEEmb h))
    rw [castLEMap_def (h := h), ← map_perm_left, hτ x, orbitMk_smul, ← castLEMap_def]

@[simp, grind =] lemma orbitMap_mk {m n : ℕ} (h : m ≤ n) (x : X.obj m) :
    X.orbitMap h (X.orbitMk x) = X.orbitMk (X.castLEMap h x) := rfl

@[simp, grind =] lemma orbitMk_map {m n : ℕ} (f : Fin m ↪ Fin n) (x : X.obj m) :
    X.orbitMk (X.map f x) = X.orbitMap (Fin.le_of_embedding f) (X.orbitMk x) :=
  let ⟨_, hσ⟩ := X.exists_perm_smul_castLEMap f; by rw [hσ x, orbitMk_smul, orbitMap_mk]

@[simp, grind =] lemma orbitMap_refl (n : ℕ) (q : X.orbitType n) : X.orbitMap (le_refl n) q = q :=
  let ⟨_, hx⟩ := X.orbitMk_surjective n q; hx ▸ by rw [orbitMap_mk, castLEMap_refl]

@[simp, grind =] lemma orbitMap_trans {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) (q : X.orbitType k) :
    X.orbitMap h₂ (X.orbitMap h₁ q) = X.orbitMap (h₁.trans h₂) q := by
  obtain ⟨_, rfl⟩ := X.orbitMk_surjective k q; rw [orbitMap_mk, orbitMap_mk, castLEMap_trans]; rfl

/-- The one-step orbit transition map $X_n / \mathfrak{S}_n \to X_{n+1} / \mathfrak{S}_{n+1}$. -/
def orbitStepMap (n : ℕ) : X.orbitType n → X.orbitType (n + 1) := X.orbitMap (Nat.le_succ n)

lemma orbitStepMap_def (n : ℕ) : X.orbitStepMap n = X.orbitMap (Nat.le_succ n) := rfl

@[simp, grind =] lemma orbitStepMap_mk (n : ℕ) (x : X.obj n) :
    X.orbitStepMap n (X.orbitMk x) = X.orbitMk (X.stepMap n x) := by
  rw [orbitStepMap_def, orbitMap_mk, castLEMap_succ]

lemma orbitStepMap_surjective_of_isGeneratedInDegreeLE {X : FISet.{u}} {d : ℕ}
    (hgen : X.IsGeneratedInDegreeLE d) {n : ℕ} (hn : d ≤ n) :
    Function.Surjective (X.orbitStepMap n) := fun q ↦ by
  rw [isGeneratedInDegreeLE_iff_perm_stepMap_surjective] at hgen
  obtain ⟨y, rfl⟩ := X.orbitMk_surjective (n + 1) q; obtain ⟨_, x, rfl⟩ := hgen n hn y
  exact ⟨X.orbitMk x, by rw [orbitStepMap_mk, orbitMk_smul]⟩

lemma orbitCount_succ_le_of_isGeneratedInDegreeLE {X : FISet.{u}} {d : ℕ}
    (hfin : X.IsFiniteDegree) (hgen : X.IsGeneratedInDegreeLE d) {n : ℕ} (hn : d ≤ n) :
    X.orbitCount (n + 1) ≤ X.orbitCount n := by
  have := hfin n; have := X.finite_orbitType n
  exact Nat.card_le_card_of_surjective _ (orbitStepMap_surjective_of_isGeneratedInDegreeLE hgen hn)

private lemma exists_antitone_tail_const {d : ℕ} {c : ℕ → ℕ}
    (hstep : ∀ n ≥ d, c (n + 1) ≤ c n) : ∃ N ≥ d, ∀ n ≥ N, c n = c N := by
  classical
  have hanti : ∀ {m n : ℕ}, d ≤ m → m ≤ n → c n ≤ c m := fun hm hmn ↦ by
    induction hmn with
    | refl => exact le_refl _
    | @step k hmk ih => exact (hstep k (hm.trans hmk)).trans ih
  have hne : ∃ k, ∃ m ≥ d, c m = k := ⟨c d, d, le_refl d, rfl⟩
  obtain ⟨N, hNd, hNc⟩ := Nat.find_spec hne
  exact ⟨N, hNd, fun n hn ↦ le_antisymm (hanti hNd hn)
    (hNc ▸ Nat.find_min' hne ⟨n, hNd.trans hn, rfl⟩)⟩

/-- The orbit counts of a finitely generated $\mathrm{FI}$-set eventually stabilize. -/
theorem exists_orbitCount_eventually_const {X : FISet.{u}} {d : ℕ}
    (hfin : X.IsFiniteDegree) (hgen : X.IsGeneratedInDegreeLE d) :
    ∃ N ≥ d, ∀ n ≥ N, X.orbitCount n = X.orbitCount N :=
  exists_antitone_tail_const fun _ hn ↦ orbitCount_succ_le_of_isGeneratedInDegreeLE hfin hgen hn

/-- Once orbit counts stabilize above the generation degree, every orbit transition map on the
tail is bijective. -/
theorem orbitMap_bijective_of_orbitCount_const {X : FISet.{u}} {d N : ℕ}
    (hfin : X.IsFiniteDegree) (hgen : X.IsGeneratedInDegreeLE d) (hdN : d ≤ N)
    (hconst : ∀ n ≥ N, X.orbitCount n = X.orbitCount N) {m n : ℕ} (hm : N ≤ m) (hmn : m ≤ n) :
    Function.Bijective (X.orbitMap hmn) := by
  induction hmn with
  | refl => rw [show X.orbitMap (le_refl m) = _root_.id from funext (X.orbitMap_refl m)]
            exact Function.bijective_id
  | @step k hmk ih =>
    classical
    rw [show X.orbitMap (Nat.le_succ_of_le hmk) = X.orbitStepMap k ∘ X.orbitMap hmk from
      funext fun q ↦ (X.orbitMap_trans hmk (Nat.le_succ k) q).symm]
    have := hfin k; have := hfin (k + 1)
    have := X.finite_orbitType k; have := X.finite_orbitType (k + 1)
    have := Fintype.ofFinite (X.orbitType k); have := Fintype.ofFinite (X.orbitType (k + 1))
    have hcard : Fintype.card (X.orbitType k) = Fintype.card (X.orbitType (k + 1)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← orbitCount_def,
        ← orbitCount_def, hconst k (hm.trans hmk),
        hconst (k + 1) ((hm.trans hmk).trans (Nat.le_succ k))]
    exact ((Fintype.bijective_iff_surjective_and_card (X.orbitStepMap k)).mpr
      ⟨orbitStepMap_surjective_of_isGeneratedInDegreeLE hgen (hdN.trans (hm.trans hmk)),
       hcard⟩).comp ih
end Orbits

/-! ### Orbit Component Decomposition and Sigma Helpers -/

section OrbitDecomposition
/-- The $\mathrm{FI}$-subset of $X$ supported on degrees $n \ge N$ consisting of the single
$\mathfrak{S}_n$-orbit pushed forward from an orbit $q \in X_N / \mathfrak{S}_N$. -/
def orbitComponent (X : FISet.{u}) (N : ℕ) (q : X.orbitType N) : FISubset X where
  carrier n := {x : X.obj n | ∃ h : N ≤ n, X.orbitMap h q = X.orbitMk x}
  map_mem f := fun ⟨h, hq⟩ ↦
    ⟨h.trans (Fin.le_of_embedding f), by rw [orbitMk_map, ← hq, orbitMap_trans]⟩

@[simp, grind =] lemma mem_orbitComponent_iff (X : FISet.{u}) (N : ℕ) (q : X.orbitType N) {n : ℕ}
    (x : X.obj n) :
    x ∈ (X.orbitComponent N q).carrier n ↔ ∃ h : N ≤ n, X.orbitMap h q = X.orbitMk x := Iff.rfl

/-- Each orbit component is pretransitive under $\mathfrak{S}_n$ in every degree $n$. -/
lemma isPretransitive_orbitComponent (X : FISet.{u}) (N : ℕ) (q : X.orbitType N) (n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin n)) ((X.orbitComponent N q).toFISet.obj n) :=
  ⟨fun x y ↦ let ⟨_, hqx⟩ := x.2; let ⟨_, hqy⟩ := y.2
    let ⟨σ, hσ⟩ := X.orbitMk_eq_iff.mp (hqx.symm.trans hqy); ⟨σ, Subtype.ext hσ⟩⟩

/-- When the orbit transition maps from degree $N$ are bijective, $X$ is tail-isomorphic from
degree $N$ to the disjoint union of its orbit components. -/
noncomputable def orbitDecompositionTailIso (X : FISet.{u}) (N : ℕ)
    (hbij : ∀ {n : ℕ} (hn : N ≤ n), Function.Bijective (X.orbitMap hn)) :
    TailIsoFrom N (sigma fun q : X.orbitType N ↦ (X.orbitComponent N q).toFISet) X where
  objEquiv {n} hn := Equiv.ofBijective (fun p ↦ p.2.1)
    ⟨fun ⟨_, _, _, hq₁⟩ ⟨_, _, _, hq₂⟩ heq ↦ by
      dsimp only at heq; subst heq; have hq := (hbij hn).1 (hq₁.trans hq₂.symm); subst hq; rfl,
     fun x ↦ let ⟨q, hq⟩ := (hbij hn).2 (X.orbitMk x); ⟨⟨q, x, hn, hq⟩, rfl⟩⟩
  naturality _ _ _ := rfl

/-- Lifting an indexed family of tail isomorphisms to their `sigma` coproduct. -/
def TailIsoFrom.sigmaCongr {ι : Type u} {N : ℕ} {F : ι → FISet.{v}} {G : ι → FISet.{w}}
    (e : ∀ i, TailIsoFrom N (F i) (G i)) : TailIsoFrom N (sigma F) (sigma G) :=
  ⟨fun hn ↦ Equiv.sigmaCongrRight fun i ↦ (e i).objEquiv hn,
   fun hm f ⟨i, x⟩ ↦ Sigma.ext rfl (heq_of_eq ((e i).naturality hm f x))⟩

/-- Reindexing a `sigma` coproduct along a bijection of index types. -/
def Iso.sigmaCongrLeft {ι : Type u} {κ : Type v} (e : ι ≃ κ) (F : κ → FISet.{w}) :
    Iso (sigma fun i ↦ F (e i)) (sigma F) :=
  ⟨fun n ↦ @Equiv.sigmaCongrLeft ι κ (fun k ↦ (F k).obj n) e, fun _ ⟨_, _⟩ ↦ rfl⟩

/-- Lifting an indexed family of global isomorphisms to their `sigma` coproduct. -/
def Iso.sigmaCongrRight {ι : Type u} {F : ι → FISet.{v}} {G : ι → FISet.{w}}
    (e : ∀ i, Iso (F i) (G i)) : Iso (sigma F) (sigma G) :=
  ⟨fun n ↦ Equiv.sigmaCongrRight fun i ↦ (e i).objEquiv n,
   fun f ⟨i, x⟩ ↦ Sigma.ext rfl (heq_of_eq ((e i).naturality f x))⟩

/-- Every `quotientTuple d H` has a pretransitive $\mathfrak{S}_n$-action in every degree $n$. -/
theorem isPretransitive_quotientTuple (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) (n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin n)) ((quotientTuple d H).obj n) :=
  ⟨Quotient.ind₂ fun e₁ e₂ ↦
    let ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₁ e₂ e₁.injective e₂.injective
    ⟨σ, congrArg (Quotient.mk _) (Function.Embedding.ext hσ)⟩⟩
end OrbitDecomposition

/-! ### Minimal Tail Coverings and Ramos–Speyer–White Theorem A -/

section TheoremA
private lemma exists_extending_emb_pair {α : Type*} [Finite α] {m n : ℕ} (hmn : m ≤ n)
    (u : α ↪ Fin m) (v : α ↪ Fin n) : ∃ g : Fin m ↪ Fin n, u.trans g = v :=
  let u' := u.trans (Fin.castLEEmb hmn)
  let ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair u' v u'.injective v.injective
  ⟨(Fin.castLEEmb hmn).trans π.toEmbedding, Function.Embedding.ext hπ⟩

private lemma exists_perm_of_range_eq {d n : ℕ} (e₁ e₂ : Fin d ↪ Fin n)
    (hrange : Set.range e₁ = Set.range e₂) :
    ∃ σ : Equiv.Perm (Fin d), σ.toEmbedding.trans e₁ = e₂ := by
  choose f hf using fun i : Fin d ↦ (hrange.symm ▸ Set.mem_range_self i : e₂ i ∈ Set.range e₁)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ hij ↦
    e₂.injective (by rw [← hf, ← hf, hij])), Function.Embedding.ext hf⟩

private def pairSumEmb {k n : ℕ} (i : Fin k) {e₁ e₂ : Fin k ↪ Fin n}
    (hdiff : ∀ j ≠ i, e₂ j = e₁ j) (hne : e₂ i ≠ e₁ i) : Fin k ⊕ Unit ↪ Fin n :=
  ⟨fun s ↦ match s with | Sum.inl j => e₁ j | Sum.inr () => e₂ i, fun a b hab ↦ by
    match a, b with
    | Sum.inl _, Sum.inl _ => exact congrArg Sum.inl (e₁.injective hab)
    | Sum.inr (), Sum.inr () => rfl
    | Sum.inl j₁, Sum.inr () =>
      exact (if hj : j₁ = i then hne (hj ▸ hab.symm)
        else hj (e₂.injective ((hdiff j₁ hj).trans hab))).elim
    | Sum.inr (), Sum.inl j₂ =>
      exact (if hj : j₂ = i then hne (hj ▸ hab)
        else hj (e₂.injective ((hdiff j₂ hj).trans hab.symm))).elim⟩

private def insertEmb {k n : ℕ} (i : Fin (k + 1)) (e : Fin k ↪ Fin n) {b : Fin n}
    (hb : b ∉ Set.range e) : Fin (k + 1) ↪ Fin n :=
  ⟨i.insertNth (α := fun _ ↦ Fin n) b e, fun x y hxy ↦ by
    by_cases hx : x = i <;> by_cases hy : y = i
    · exact hx.trans hy.symm
    · subst hx; obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hy
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
      exact (hb ⟨l, hxy.symm⟩).elim
    · subst hy; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hxy
      exact (hb ⟨j, hxy⟩).elim
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx; obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hy
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hxy
      exact congrArg i.succAbove (e.injective hxy)⟩

private lemma exists_not_mem_finset {n : ℕ} (S : Finset (Fin n)) (hcard : S.card < n) :
    ∃ c : Fin n, c ∉ S := by
  by_contra h; push Not at h
  have := Finset.card_le_card (show Finset.univ ⊆ S from fun x _ ↦ h x)
  simp only [Finset.card_univ, Fintype.card_fin] at this; omega

private structure TailCover (Y : FISet.{u}) (k N : ℕ) : Type u where
  le_thresh : k ≤ N
  toFun : ∀ {n : ℕ}, N ≤ n → (Fin k ↪ Fin n) → Y.obj n
  naturality : ∀ {m n : ℕ} (hm : N ≤ m) (g : Fin m ↪ Fin n) (e : Fin k ↪ Fin m),
    Y.map g (toFun hm e) = toFun (hm.trans (Fin.le_of_embedding g)) (e.trans g)
  surjective : ∀ {n : ℕ} (hn : N ≤ n), Function.Surjective (toFun hn)

private lemma orbitComponent_has_tailCover {X : FISet.{u}} {g N : ℕ}
    (hgen : X.IsGeneratedInDegreeLE g) (hgN : g ≤ N) (q : X.orbitType N) :
    ∃ m ≤ g, Nonempty (TailCover (X.orbitComponent N q).toFISet m N) := by
  obtain ⟨x, hxq⟩ := X.orbitMk_surjective N q; obtain ⟨m, hmg, f, x₀, hx₀⟩ := hgen N x
  refine ⟨m, hmg, ⟨hmg.trans hgN,
    fun {n} hn e ↦ ⟨X.map e x₀, hn, by rw [← hxq, ← hx₀, orbitMk_map, orbitMk_map, orbitMap_trans]⟩,
    fun _ h e ↦ Subtype.ext (X.map_comp h e x₀).symm, fun {n} hn ⟨y, _, hqy⟩ ↦ ?_⟩⟩
  obtain ⟨σ, hσ⟩ := X.orbitMk_eq_iff.mp (by rw [← orbitMap_mk, hxq, hqy] :
    X.orbitMk (X.castLEMap hn x) = X.orbitMk y)
  refine ⟨f.trans ((Fin.castLEEmb hn).trans σ.toEmbedding), Subtype.ext ?_⟩
  change X.map (f.trans ((Fin.castLEEmb hn).trans σ.toEmbedding)) x₀ = y
  rw [X.map_comp, hx₀, map_perm_right, ← castLEMap_def, hσ]

private lemma cover_eq_of_differ_at_one {Y : FISet.{u}} {k N n : ℕ} (C : TailCover Y k N)
    (hn : N ≤ n) (i : Fin k) {e₁ e₁' : Fin k ↪ Fin n}
    (heq : C.toFun hn e₁ = C.toFun hn e₁') (hdiff : ∀ j ≠ i, e₁' j = e₁ j) (hne : e₁' i ≠ e₁ i)
    {m : ℕ} (hm : n ≤ m) (f₁ f₂ : Fin k ↪ Fin m) (hf : ∀ j ≠ i, f₂ j = f₁ j) :
    C.toFun (hn.trans hm) f₁ = C.toFun (hn.trans hm) f₂ := by
  by_cases hfi : f₂ i = f₁ i
  · rw [show f₁ = f₂ from Function.Embedding.ext fun j ↦
      if hj : j = i then hj ▸ hfi.symm else (hf j hj).symm]
  · obtain ⟨g, hg⟩ := exists_extending_emb_pair hm (pairSumEmb i hdiff hne) (pairSumEmb i hf hfi)
    have h₁ : e₁.trans g = f₁ := Function.Embedding.ext fun j ↦ DFunLike.congr_fun hg (Sum.inl j)
    have h₂ : e₁'.trans g = f₂ := Function.Embedding.ext fun j ↦ by
      by_cases hj : j = i
      · subst hj; exact DFunLike.congr_fun hg (Sum.inr ())
      · change g (e₁' j) = f₂ j; rw [hdiff j hj, hf j hj]; exact DFunLike.congr_fun hg (Sum.inl j)
    have hnat₁ := C.naturality hn g e₁; have hnat₂ := C.naturality hn g e₁'
    rw [h₁] at hnat₁; rw [h₂] at hnat₂; rw [← hnat₁, heq, hnat₂]

private lemma range_eq_of_min_tailCover {Y : FISet.{u}} {k N : ℕ} (C : TailCover Y k N)
    (hmin : ∀ k' < k, ∀ N', IsEmpty (TailCover Y k' N'))
    {n : ℕ} (hn : max N (2 * k + 1) ≤ n) {e₁ e₂ : Fin k ↪ Fin n}
    (heq : C.toFun ((le_max_left _ _).trans hn) e₁ = C.toFun ((le_max_left _ _).trans hn) e₂) :
    Set.range e₁ = Set.range e₂ := by
  classical
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have h2k : 2 * k + 1 ≤ n := (le_max_right _ _).trans hn
  by_contra hne_range
  have hsub : ¬ Set.range e₁ ⊆ Set.range e₂ := fun hs ↦ hne_range <| by
    have hfeq := Finset.eq_of_subset_of_card_le
      (show Finset.univ.map e₁ ⊆ Finset.univ.map e₂ from fun a ha ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨l, hl⟩ := hs ⟨j, rfl⟩
        exact Finset.mem_map.mpr ⟨l, Finset.mem_univ _, hl⟩)
      (by simp)
    exact Set.ext fun a ↦ by simpa using Finset.ext_iff.mp hfeq a
  obtain ⟨_, ⟨i, rfl⟩, hi_not⟩ := Set.not_subset.mp hsub
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    obtain ⟨c, hc⟩ := exists_not_mem_finset (Finset.univ.map e₁ ∪ Finset.univ.map e₂) <| by
      have := Finset.card_union_le (Finset.univ.map e₁) (Finset.univ.map e₂)
      simp at this; omega
    have hc₁ : c ∉ Set.range e₁ := by simpa using fun h ↦ hc (Finset.mem_union_left _ h)
    have hc₂ : c ∉ Set.range e₂ := by simpa using fun h ↦ hc (Finset.mem_union_right _ h)
    let τ : Equiv.Perm (Fin n) := Equiv.swap (e₁ i) c
    have hτe₂ : e₂.trans τ.toEmbedding = e₂ := Function.Embedding.ext fun j ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi_not ⟨j, h⟩) (fun h ↦ hc₂ ⟨j, h⟩)
    let e₁' := e₁.trans τ.toEmbedding
    have he₁'_eq : C.toFun hNn e₁ = C.toFun hNn e₁' := by
      have h1 := C.naturality hNn τ.toEmbedding e₁; have h2 := C.naturality hNn τ.toEmbedding e₂
      rw [hτe₂] at h2; rw [heq, ← h2, ← heq, h1]
    have hdiff : ∀ j ≠ i, e₁' j = e₁ j := fun j hj ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hj (e₁.injective h)) (fun h ↦ hc₁ ⟨j, h⟩)
    have hne : e₁' i ≠ e₁ i := by
      change Equiv.swap (e₁ i) c (e₁ i) ≠ e₁ i
      rw [Equiv.swap_apply_left]; exact fun h ↦ hc₁ ⟨i, h.symm⟩
    have hmiss : ∀ {m : ℕ}, n ≤ m → ∀ e : Fin k' ↪ Fin m, ∃ b : Fin m, b ∉ Set.range e :=
      fun hm e ↦ let ⟨b, hb⟩ := exists_not_mem_finset (Finset.univ.map e) (by simp; omega)
        ⟨b, by simpa using hb⟩
    let ψ : ∀ {m : ℕ}, n ≤ m → (Fin k' ↪ Fin m) → Y.obj m := fun hm e ↦
      C.toFun (hNn.trans hm) (insertEmb i e (Classical.choose_spec (hmiss hm e)))
    have hψ : ∀ {m : ℕ} (hm : n ≤ m) (e : Fin k' ↪ Fin m) (b : Fin m) (hb : b ∉ Set.range e),
        ψ hm e = C.toFun (hNn.trans hm) (insertEmb i e hb) := fun hm e b hb ↦
      cover_eq_of_differ_at_one C hNn i he₁'_eq hdiff hne hm _ _ fun j hj ↦ by
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
        exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin _) i _ _ l).trans
          (Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin _) i _ _ l).symm
    exact (hmin k' (Nat.lt_succ_self k') n).false
      { le_thresh := by omega, toFun := ψ
        naturality := fun hm₁ g e ↦ by
          obtain ⟨b, hb⟩ := hmiss hm₁ e
          have hgb : g b ∉ Set.range (e.trans g) := fun ⟨j, hj⟩ ↦ hb ⟨j, g.injective hj⟩
          rw [hψ hm₁ e b hb, hψ (hm₁.trans (Fin.le_of_embedding g)) (e.trans g) (g b) hgb,
            C.naturality (hNn.trans hm₁) g (insertEmb i e hb)]
          refine congrArg _ (Function.Embedding.ext fun j ↦ ?_)
          by_cases hj : j = i
          · rw [hj]
            change g (i.insertNth (α := fun _ ↦ Fin _) b e i) =
              i.insertNth (α := fun _ ↦ Fin _) (g b) (e.trans g) i
            rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
            change g (i.insertNth (α := fun _ ↦ Fin _) b e (i.succAbove l)) =
              i.insertNth (α := fun _ ↦ Fin _) (g b) (e.trans g) (i.succAbove l)
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
        surjective := fun hm y ↦ by
          obtain ⟨f, rfl⟩ := C.surjective (hNn.trans hm) y
          let e : Fin k' ↪ Fin _ := (Fin.succAboveEmb i).trans f
          have hfi : f i ∉ Set.range e := fun ⟨j, hj⟩ ↦ Fin.succAbove_ne i j (f.injective hj)
          refine ⟨e, ?_⟩; rw [hψ hm e (f i) hfi]
          refine congrArg _ (Function.Embedding.ext fun j ↦ ?_)
          by_cases hj : j = i
          · rw [hj]
            exact Fin.insertNth_apply_same (α := fun _ ↦ Fin _) i (f i) e
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin _) i (f i) e l }

private def coverStab {Y : FISet.{u}} {k N : ℕ} (C : TailCover Y k N) {n : ℕ} (hn : N ≤ n)
    (e : Fin k ↪ Fin n) : Subgroup (Equiv.Perm (Fin k)) where
  carrier := {σ | C.toFun hn (σ.toEmbedding.trans e) = C.toFun hn e}
  one_mem' := congrArg (C.toFun hn) (Function.Embedding.ext fun _ ↦ rfl)
  mul_mem' {σ τ} hσ hτ := by
    obtain ⟨σt, hσt⟩ := Equiv.Perm.exists_extending_pair e (σ.toEmbedding.trans e)
      e.injective (σ.toEmbedding.trans e).injective
    have he : e.trans σt.toEmbedding = σ.toEmbedding.trans e := Function.Embedding.ext hσt
    have hm : (τ.toEmbedding.trans e).trans σt.toEmbedding = (σ * τ).toEmbedding.trans e :=
      Function.Embedding.ext fun i ↦ hσt (τ i)
    change C.toFun hn ((σ * τ).toEmbedding.trans e) = C.toFun hn e
    rw [← hm, ← C.naturality hn σt.toEmbedding _, hτ, C.naturality hn σt.toEmbedding e, he, hσ]
  inv_mem' {σ} hσ := by
    obtain ⟨σt, hσt⟩ := Equiv.Perm.exists_extending_pair e (σ.toEmbedding.trans e)
      e.injective (σ.toEmbedding.trans e).injective
    have he : e.trans σt.toEmbedding = σ.toEmbedding.trans e := Function.Embedding.ext hσt
    have hi : (σ⁻¹.toEmbedding.trans e).trans σt.toEmbedding = e :=
      Function.Embedding.ext fun i ↦ by change σt (e (σ⁻¹ i)) = e i; rw [hσt (σ⁻¹ i)]; simp
    apply (Y.permEquiv σt).injective; change Y.map σt.toEmbedding _ = Y.map σt.toEmbedding _
    rw [C.naturality hn σt.toEmbedding _, C.naturality hn σt.toEmbedding _, hi, he, hσ]

private lemma coverStab_eq_of_same_deg {Y : FISet.{u}} {k N n : ℕ} (C : TailCover Y k N)
    (hn : N ≤ n) (e₁ e₂ : Fin k ↪ Fin n) : coverStab C hn e₁ = coverStab C hn e₂ := by
  ext σ; obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair e₁ e₂ e₁.injective e₂.injective
  have he : e₁.trans π.toEmbedding = e₂ := Function.Embedding.ext hπ
  have hσe : (σ.toEmbedding.trans e₁).trans π.toEmbedding = σ.toEmbedding.trans e₂ :=
    Function.Embedding.ext fun i ↦ hπ (σ i)
  change C.toFun hn (σ.toEmbedding.trans e₁) = C.toFun hn e₁ ↔
    C.toFun hn (σ.toEmbedding.trans e₂) = C.toFun hn e₂
  refine ⟨fun h ↦ by rw [← hσe, ← he, ← C.naturality hn π.toEmbedding,
      ← C.naturality hn π.toEmbedding, h], fun h ↦ (Y.permEquiv π).injective <| by
    change Y.map π.toEmbedding _ = Y.map π.toEmbedding _
    rw [C.naturality hn π.toEmbedding, C.naturality hn π.toEmbedding, hσe, he, h]⟩

private lemma coverStab_mono {Y : FISet.{u}} {k N m n : ℕ} (C : TailCover Y k N)
    (hm : N ≤ m) (hmn : m ≤ n) :
    coverStab C hm (Fin.castLEEmb (C.le_thresh.trans hm)) ≤
      coverStab C (hm.trans hmn) (Fin.castLEEmb (C.le_thresh.trans (hm.trans hmn))) := fun σ hσ ↦ by
  have h1 : (Fin.castLEEmb (C.le_thresh.trans hm)).trans (Fin.castLEEmb hmn) =
      Fin.castLEEmb (C.le_thresh.trans (hm.trans hmn)) := Function.Embedding.ext fun _ ↦ rfl
  have h2 : (σ.toEmbedding.trans (Fin.castLEEmb (C.le_thresh.trans hm))).trans (Fin.castLEEmb hmn) =
      σ.toEmbedding.trans (Fin.castLEEmb (C.le_thresh.trans (hm.trans hmn))) :=
    Function.Embedding.ext fun _ ↦ rfl
  change C.toFun (hm.trans hmn) _ = C.toFun (hm.trans hmn) _
  rw [← h2, ← h1, ← C.naturality hm (Fin.castLEEmb hmn), ← C.naturality hm (Fin.castLEEmb hmn)]
  exact congrArg (Y.map (Fin.castLEEmb hmn)) hσ

private lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite H; have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hbij := (Fintype.bijective_iff_injective_and_card (Set.inclusion hle)).mpr
    ⟨Set.inclusion_injective hle, hcard⟩
  ext g; refine ⟨fun hg ↦ hle hg, fun hg ↦ ?_⟩
  obtain ⟨⟨h, hh⟩, heq⟩ := hbij.2 ⟨g, hg⟩; have hhg : h = g := congrArg Subtype.val heq
  exact hhg ▸ hh

private lemma exists_tailIsoFrom_quotientTuple_of_tailCover {Y : FISet.{u}} {m N₀ : ℕ}
    (hcov : Nonempty (TailCover Y m N₀)) :
    ∃ k ≤ m, ∃ (H : Subgroup (Equiv.Perm (Fin k))) (N : ℕ),
      Nonempty (TailIsoFrom N (quotientTuple k H) Y) := by
  classical
  have hex : ∃ k, ∃ N, Nonempty (TailCover Y k N) := ⟨m, N₀, hcov⟩
  let k := Nat.find hex; have hkm : k ≤ m := Nat.find_min' hex ⟨N₀, hcov⟩
  obtain ⟨N, ⟨C⟩⟩ := Nat.find_spec hex
  have hmin : ∀ k' < k, ∀ N', IsEmpty (TailCover Y k' N') := fun k' hk' N' ↦
    ⟨fun c ↦ Nat.find_min hex hk' ⟨N', ⟨c⟩⟩⟩
  let N₂ : ℕ := max N (2 * k + 1)
  let stabAt (n : ℕ) (h : N₂ ≤ n) := coverStab C ((le_max_left _ _).trans h)
    (Fin.castLEEmb (C.le_thresh.trans ((le_max_left _ _).trans h)))
  let c : ℕ → ℕ := fun n ↦
    if h : N₂ ≤ n then Nat.card (Equiv.Perm (Fin k)) - Nat.card (stabAt n h) else 0
  have hcVal : ∀ {n : ℕ} (hn : N₂ ≤ n),
      c n = Nat.card (Equiv.Perm (Fin k)) - Nat.card (stabAt n hn) := fun hn ↦ by
    simp only [c, hn, ↓reduceDIte]
  have hstep : ∀ n ≥ N₂, c (n + 1) ≤ c n := fun n hn ↦ by
    have hn' := hn.trans (Nat.le_succ n)
    have hle := coverStab_mono C ((le_max_left _ _).trans hn) (Nat.le_succ n)
    have hle' : Nat.card (stabAt n hn) ≤ Nat.card (stabAt (n + 1) hn') :=
      Nat.card_le_card_of_injective (fun x : stabAt n hn ↦ (⟨x.1, hle x.2⟩ : stabAt (n + 1) hn'))
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by simpa using h)
    rw [hcVal hn, hcVal hn']; exact Nat.sub_le_sub_left hle' _
  obtain ⟨N₃, hN₂N₃, hconst⟩ := exists_antitone_tail_const hstep
  have hNN₃ : N ≤ N₃ := (le_max_left _ _).trans hN₂N₃
  let H := stabAt N₃ hN₂N₃
  have hle_perm : ∀ K : Subgroup (Equiv.Perm (Fin k)),
      Nat.card K ≤ Nat.card (Equiv.Perm (Fin k)) := fun _ ↦
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hstab_eq : ∀ {n : ℕ} (hn : N₃ ≤ n) (e : Fin k ↪ Fin n),
      coverStab C (hNN₃.trans hn) e = H := fun {n} hn e ↦ by
    rw [coverStab_eq_of_same_deg C (hNN₃.trans hn) e
      (Fin.castLEEmb (C.le_thresh.trans (hNN₃.trans hn)))]
    have hN₂n := hN₂N₃.trans hn; have hle : H ≤ stabAt n hN₂n := coverStab_mono C hNN₃ hn
    have h1 := hconst n hn; rw [hcVal hN₂n, hcVal hN₂N₃] at h1
    have hcard : Nat.card H = Nat.card (stabAt n hN₂n) := by
      have ha : Nat.card (stabAt N₃ hN₂N₃) ≤ Nat.card (Equiv.Perm (Fin k)) := hle_perm _
      have hb : Nat.card (stabAt n hN₂n) ≤ Nat.card (Equiv.Perm (Fin k)) := hle_perm _
      change Nat.card (stabAt N₃ hN₂N₃) = Nat.card (stabAt n hN₂n); omega
    exact (subgroup_eq_of_le_of_card_eq hle hcard).symm
  refine ⟨k, hkm, H, N₃, ⟨{
    objEquiv := fun {n} hn ↦ Equiv.ofBijective
      (Quotient.lift (C.toFun (hNN₃.trans hn)) fun e₁ _ ⟨σ, hσ, hσe⟩ ↦ by
        have hσ' : σ ∈ coverStab C (hNN₃.trans hn) e₁ := (hstab_eq hn e₁).symm ▸ hσ
        rw [← hσe]; exact hσ'.symm)
      ⟨Quotient.ind₂ fun e₁ e₂ hq ↦ by
        obtain ⟨σ, hσe⟩ := exists_perm_of_range_eq e₁ e₂
          (range_eq_of_min_tailCover C hmin (hN₂N₃.trans hn) hq)
        have hσ : σ ∈ coverStab C (hNN₃.trans hn) e₁ := by
          change C.toFun (hNN₃.trans hn) (σ.toEmbedding.trans e₁) = _; rw [hσe]; exact hq.symm
        exact Quotient.sound ⟨σ, (hstab_eq hn e₁) ▸ hσ, hσe⟩,
       fun y ↦ let ⟨e, he⟩ := C.surjective (hNN₃.trans hn) y
        ⟨Quotient.mk (quotientTupleSetoid k H n) e, he⟩⟩
    naturality := fun hm' g ↦ Quotient.ind fun e ↦ (C.naturality (hNN₃.trans hm') g e).symm }⟩⟩

/-- **Ramos–Speyer–White Theorem A** (with generation-degree bound): every finite-degree
$\mathrm{FI}$-set generated in degree $\le g$ is tail-isomorphic to a finite disjoint union of
quotient-tuple $\mathrm{FI}$-sets $M(d_i) / H_i$ with $d_i \le g$. -/
theorem exists_tailIsoFrom_sigma_quotientTuple_le {X : FISet.{u}} {g : ℕ}
    (hfin : X.IsFiniteDegree) (hgen : X.IsGeneratedInDegreeLE g) :
    ∃ (N r : ℕ) (d : Fin r → ℕ) (H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))),
      (∀ i, d i ≤ g) ∧
      Nonempty (TailIsoFrom N (sigma fun i : Fin r ↦ quotientTuple (d i) (H i)) X) := by
  classical
  obtain ⟨N₁, hgN₁, hconst⟩ := exists_orbitCount_eventually_const hfin hgen
  have hbij : ∀ {n : ℕ} (hn : N₁ ≤ n), Function.Bijective (X.orbitMap hn) := fun hn ↦
    orbitMap_bijective_of_orbitCount_const hfin hgen hgN₁ hconst (le_refl N₁) hn
  have := hfin N₁; have := X.finite_orbitType N₁
  let r := Nat.card (X.orbitType N₁)
  let eIdx : Fin r ≃ X.orbitType N₁ := (Finite.equivFin (X.orbitType N₁)).symm
  have hcomp : ∀ i : Fin r, ∃ d ≤ g, ∃ (H : Subgroup (Equiv.Perm (Fin d))) (M : ℕ),
      Nonempty (TailIsoFrom M (quotientTuple d H) (X.orbitComponent N₁ (eIdx i)).toFISet) :=
    fun i ↦ let ⟨_, hmg, hcov⟩ := orbitComponent_has_tailCover hgen hgN₁ (eIdx i)
      let ⟨d, hdm, H, M, hM⟩ := exists_tailIsoFrom_quotientTuple_of_tailCover hcov
      ⟨d, hdm.trans hmg, H, M, hM⟩
  choose d hdg H M hM using hcomp
  let N : ℕ := max N₁ (Finset.univ.sup M)
  let isoComp : TailIsoFrom N (sigma fun i : Fin r ↦ quotientTuple (d i) (H i))
      (sigma fun i : Fin r ↦ (X.orbitComponent N₁ (eIdx i)).toFISet) :=
    TailIsoFrom.sigmaCongr fun i : Fin r ↦ (Classical.choice (hM i)).mono (N' := N)
      ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans (le_max_right N₁ _))
  exact ⟨N, r, d, H, hdg, ⟨(isoComp.trans (TailIsoFrom.ofIso N
    (Iso.sigmaCongrLeft eIdx fun q ↦ (X.orbitComponent N₁ q).toFISet))).trans
    ((orbitDecompositionTailIso X N₁ hbij).mono (N' := N) (le_max_left N₁ _))⟩⟩

/-- **Ramos–Speyer–White Theorem A**: every finitely generated $\mathrm{FI}$-set is
tail-isomorphic to a finite disjoint union of quotient-tuple $\mathrm{FI}$-sets $M(d_i) / H_i$. -/
theorem exists_tailIsoFrom_sigma_quotientTuple {X : FISet.{u}} (hX : X.IsFinitelyGenerated) :
    ∃ (N r : ℕ) (d : Fin r → ℕ) (H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))),
      Nonempty (TailIsoFrom N (sigma fun i : Fin r ↦ quotientTuple (d i) (H i)) X) :=
  let ⟨_, hgen⟩ := hX.2
  let ⟨N, r, d, H, _, he⟩ := exists_tailIsoFrom_sigma_quotientTuple_le hX.1 hgen; ⟨N, r, d, H, he⟩
end TheoremA

/-! ### Noetherianity and Eventual Injectivity -/

section Noetherianity
/-- Every $\mathrm{FI}$-subset of a finitely generated $\mathrm{FI}$-set is finitely generated
(Noetherianity of `FISet`). -/
theorem _root_.FISubset.isFinitelyGenerated {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    (S : FISubset X) : S.toFISet.IsFinitelyGenerated := by
  classical
  refine ⟨fun n ↦ by have := hX.1 n; exact Subtype.finite, ?_⟩
  obtain ⟨N, r, d, H, ⟨e⟩⟩ := exists_tailIsoFrom_sigma_quotientTuple hX
  let hits (i : Fin r) : Prop :=
    ∃ m, ∃ hm : N ≤ m, ∃ y : (quotientTuple (d i) (H i)).obj m, e.objEquiv hm ⟨i, y⟩ ∈ S.carrier m
  let mWit (i : Fin r) : ℕ := if h : hits i then Classical.choose h else 0
  let M : ℕ := max N (Finset.univ.sup mWit)
  refine ⟨M, fun n ⟨x, hx⟩ ↦ ?_⟩
  by_cases hn : n ≤ M
  · exact ⟨n, hn, Function.Embedding.refl (Fin n), ⟨x, hx⟩, S.toFISet.map_id n ⟨x, hx⟩⟩
  · have hMn : M < n := Nat.lt_of_not_ge hn; have hNn : N ≤ n := (le_max_left _ _).trans hMn.le
    rcases hp : (e.objEquiv hNn).symm x with ⟨i, z⟩
    have hp_eq : e.objEquiv hNn ⟨i, z⟩ = x := by rw [← hp, (e.objEquiv hNn).apply_symm_apply]
    have hhit : hits i := ⟨n, hNn, z, hp_eq.symm ▸ hx⟩
    have hm_le : mWit i ≤ M :=
      (Finset.le_sup (f := mWit) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hm_def : mWit i = Classical.choose hhit := by simp only [mWit, hhit, ↓reduceDIte]
    obtain ⟨hmN, y, hy⟩ := Classical.choose_spec hhit
    have hmn : Classical.choose hhit ≤ n := (hm_def ▸ hm_le).trans hMn.le
    obtain ⟨σ, hσ⟩ := (isPretransitive_quotientTuple (d i) (H i) n).exists_smul_eq
      ((quotientTuple (d i) (H i)).map (Fin.castLEEmb hmn) y) z
    let g := (Fin.castLEEmb hmn).trans σ.toEmbedding
    refine ⟨Classical.choose hhit, hm_def ▸ hm_le, g, ⟨e.objEquiv hmN ⟨i, y⟩, hy⟩, Subtype.ext ?_⟩
    change X.map g (e.objEquiv hmN ⟨i, y⟩) = x; rw [← e.naturality hmN g ⟨i, y⟩]
    have hmap : (sigma fun j : Fin r ↦ quotientTuple (d j) (H j)).map g ⟨i, y⟩ = ⟨i, z⟩ :=
      Sigma.ext rfl (heq_of_eq <| by
        change (quotientTuple (d i) (H i)).map g y = z; rw [map_perm_right]; exact hσ)
    rw [hmap, hp_eq]

/-- Every ascending chain of $\mathrm{FI}$-subsets of a finitely generated $\mathrm{FI}$-set
stabilizes. -/
theorem exists_stabilizes_of_monotone {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    (S : ℕ →o FISubset X) : ∃ K : ℕ, ∀ k ≥ K, S k = S K := by
  classical
  let T : FISubset X := sSup (Set.range S); obtain ⟨_, D, hD⟩ := T.isFinitelyGenerated hX
  let ι := Σ m : Fin (D + 1), {x : X.obj m.1 // x ∈ T.carrier m.1}
  have _ : Finite ι := by
    have : ∀ m : Fin (D + 1), Finite (X.obj m.1) := fun m ↦ hX.1 m.1
    exact inferInstance
  have hmem : ∀ m (x : X.obj m), x ∈ T.carrier m → ∃ k, x ∈ (S k).carrier m := fun m x hx ↦ by
    rw [FISubset.sSup_carrier] at hx
    obtain ⟨_, ⟨k, rfl⟩, hxU⟩ := Set.mem_iUnion₂.mp hx; exact ⟨k, hxU⟩
  choose kWit hkWit using fun p : ι ↦ hmem p.1.1 p.2.1 p.2.2
  have _ : Fintype ι := Fintype.ofFinite ι; let K : ℕ := Finset.univ.sup kWit
  refine ⟨K, fun k hk ↦ le_antisymm ((le_sSup (Set.mem_range_self k)).trans ?_) (S.monotone hk)⟩
  intro n y hy; obtain ⟨m, hmD, f, ⟨x₀, hx₀⟩, hxy⟩ := hD n ⟨y, hy⟩
  have hx₀y : X.map f x₀ = y := congrArg Subtype.val hxy
  exact hx₀y ▸ (S K).map_mem f (S.monotone (Finset.le_sup (f := kWit)
    (Finset.mem_univ (⟨⟨m, Nat.lt_succ_of_le hmD⟩, ⟨x₀, hx₀⟩⟩ : ι))) m (hkWit _))

/-- The lattice of $\mathrm{FI}$-subsets of a finitely generated $\mathrm{FI}$-set is
Noetherian (`WellFoundedGT`). -/
theorem wellFoundedGT_fisubset {X : FISet.{u}} (hX : X.IsFinitelyGenerated) :
    WellFoundedGT (FISubset X) :=
  wellFoundedGT_iff_monotone_chain_condition.mpr fun S ↦
    let ⟨K, hK⟩ := exists_stabilizes_of_monotone hX S; ⟨K, fun k hk ↦ (hK k hk).symm⟩

/-- Every finitely generated $\mathrm{FI}$-set is eventually injective. -/
theorem IsFinitelyGenerated.isEventuallyInjective {X : FISet.{u}} (hX : X.IsFinitelyGenerated) :
    X.IsEventuallyInjective :=
  let ⟨_, _, d, H, ⟨e⟩⟩ := exists_tailIsoFrom_sigma_quotientTuple hX
  e.isEventuallyInjective_iff.mp <| IsInjective.isEventuallyInjective
    (isInjective_sigma fun i ↦ isInjective_quotientTuple (d i) (H i))
end Noetherianity

/-! ### Cardinality Polynomiality -/

section Polynomiality
/-- The rational cardinality polynomial $\frac{1}{|H|} X^{\underline{d}} \in \mathbb{Q}[X]$
for `quotientTuple d H`. -/
noncomputable def quotientTupleCardPoly (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) :
    Polynomial ℚ :=
  C (1 / (Nat.card H : ℚ)) * descPochhammer ℚ d

lemma quotientTupleCardPoly_def (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) :
    quotientTupleCardPoly d H = C (1 / (Nat.card H : ℚ)) * descPochhammer ℚ d := rfl

private lemma card_subgroup_pos_rat {d : ℕ} (H : Subgroup (Equiv.Perm (Fin d))) :
    (0 : ℚ) < (Nat.card H : ℚ) := Nat.cast_pos.mpr (Nat.card_pos (α := H))

@[simp, grind =] lemma quotientTupleCardPoly_eval_nat (d : ℕ)
    (H : Subgroup (Equiv.Perm (Fin d))) (n : ℕ) :
    (quotientTupleCardPoly d H).eval (n : ℚ) = (n.descFactorial d : ℚ) / (Nat.card H : ℚ) := by
  rw [quotientTupleCardPoly_def, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]; ring

/-- For every $n \in \mathbb{N}$ (including $n < d$), the cardinality of `(quotientTuple d H).obj n`
equals the evaluation of `quotientTupleCardPoly d H` at $n$. -/
theorem natCard_quotientTuple_cast_eq_eval (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) (n : ℕ) :
    (Nat.card ((quotientTuple d H).obj n) : ℚ) = (quotientTupleCardPoly d H).eval (n : ℚ) := by
  rw [quotientTupleCardPoly_eval_nat]
  have hmul : (Nat.card ((quotientTuple d H).obj n) : ℚ) * (Nat.card H : ℚ) =
      (n.descFactorial d : ℚ) := by exact_mod_cast natCard_quotientTuple_mul_card d H n
  exact (eq_div_iff (card_subgroup_pos_rat H).ne').mpr hmul

lemma quotientTupleCardPoly_ne_zero (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) :
    quotientTupleCardPoly d H ≠ 0 := by
  rw [quotientTupleCardPoly_def]
  exact mul_ne_zero (C_ne_zero.mpr (div_ne_zero one_ne_zero (card_subgroup_pos_rat H).ne'))
    (monic_descPochhammer ℚ d).ne_zero

@[simp, grind =] lemma quotientTupleCardPoly_natDegree (d : ℕ)
    (H : Subgroup (Equiv.Perm (Fin d))) : (quotientTupleCardPoly d H).natDegree = d := by
  rw [quotientTupleCardPoly_def,
    natDegree_C_mul (div_ne_zero one_ne_zero (card_subgroup_pos_rat H).ne'),
    descPochhammer_natDegree]

@[simp, grind =] lemma quotientTupleCardPoly_leadingCoeff (d : ℕ)
    (H : Subgroup (Equiv.Perm (Fin d))) :
    (quotientTupleCardPoly d H).leadingCoeff = 1 / (Nat.card H : ℚ) := by
  rw [quotientTupleCardPoly_def, leadingCoeff_mul, leadingCoeff_C,
    (monic_descPochhammer ℚ d).leadingCoeff, mul_one]

lemma quotientTupleCardPoly_coeff_self (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) :
    (quotientTupleCardPoly d H).coeff d = 1 / (Nat.card H : ℚ) := by
  rw [← quotientTupleCardPoly_leadingCoeff d H, leadingCoeff, quotientTupleCardPoly_natDegree]

lemma quotientTupleCardPoly_coeff_of_gt (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) {k : ℕ}
    (hk : d < k) : (quotientTupleCardPoly d H).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [quotientTupleCardPoly_natDegree]; exact hk)

private lemma natCard_sigma_quotientTuple_cast {r : ℕ} (d : Fin r → ℕ)
    (H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))) (n : ℕ) :
    (Nat.card ((sigma fun i : Fin r ↦ quotientTuple (d i) (H i)).obj n) : ℚ) =
      (∑ i : Fin r, quotientTupleCardPoly (d i) (H i)).eval (n : ℚ) := by
  classical
  have : ∀ i : Fin r, Fintype ((quotientTuple (d i) (H i)).obj n) := fun i ↦
    @Fintype.ofFinite _ (isFiniteDegree_quotientTuple (d i) (H i) n)
  have hcard : Nat.card (Σ i : Fin r, (quotientTuple (d i) (H i)).obj n) =
      ∑ i : Fin r, Nat.card ((quotientTuple (d i) (H i)).obj n) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [sigma_obj, hcard, Nat.cast_sum]
  change _ = evalRingHom (n : ℚ) (∑ i : Fin r, quotientTupleCardPoly (d i) (H i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ natCard_quotientTuple_cast_eq_eval (d i) (H i) n

/-- Two polynomials over $\mathbb{Q}$ agreeing on a tail of $\mathbb{N}$ are equal. -/
theorem polynomial_eq_of_eventually_eval_nat {P Q : Polynomial ℚ} {N : ℕ}
    (h : ∀ n ≥ N, P.eval (n : ℚ) = Q.eval (n : ℚ)) : P = Q := by
  classical
  by_contra hne; have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℚ := (Finset.range ((P - Q).natDegree + 1)).image fun k ↦ ((N + k : ℕ) : ℚ)
  have hcard_s : s.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ hab ↦ by
      have := Nat.cast_injective (R := ℚ) hab; omega, Finset.card_range]
  have hsub_roots : s ⊆ (P - Q).roots.toFinset := fun q hq ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub,
      h (N + k) (Nat.le_add_right N k), sub_self]
  have := (Finset.card_le_card hsub_roots).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' (P - Q)))
  omega

/-- Every finitely generated $\mathrm{FI}$-set has a unique eventual cardinality polynomial over
$\mathbb{Q}$. -/
theorem existsUnique_card_polynomial_of_isFinitelyGenerated {X : FISet.{u}}
    (hX : X.IsFinitelyGenerated) :
    ∃! P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N, (Nat.card (X.obj n) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨N, r, d, H, ⟨e⟩⟩ := exists_tailIsoFrom_sigma_quotientTuple hX
  let P := ∑ i : Fin r, quotientTupleCardPoly (d i) (H i)
  have hP : ∀ n ≥ N, (Nat.card (X.obj n) : ℚ) = P.eval (n : ℚ) := fun n hn ↦ by
    rw [← e.natCard_eq hn]; exact natCard_sigma_quotientTuple_cast d H n
  exact ⟨P, ⟨N, hP⟩, fun Q ⟨N', hQ⟩ ↦ polynomial_eq_of_eventually_eval_nat (N := max N N')
    fun n hn ↦ (hQ n ((le_max_right N N').trans hn)).symm.trans
      (hP n ((le_max_left N N').trans hn))⟩

/-- The unique eventual cardinality polynomial of a finitely generated $\mathrm{FI}$-set $X$. -/
noncomputable def cardPoly {X : FISet.{u}} (hX : X.IsFinitelyGenerated) : Polynomial ℚ :=
  Classical.choose (existsUnique_card_polynomial_of_isFinitelyGenerated hX).exists

lemma cardPoly_spec {X : FISet.{u}} (hX : X.IsFinitelyGenerated) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.card (X.obj n) : ℚ) = (cardPoly hX).eval (n : ℚ) :=
  Classical.choose_spec (existsUnique_card_polynomial_of_isFinitelyGenerated hX).exists

lemma cardPoly_eq {X : FISet.{u}} (hX : X.IsFinitelyGenerated) {P : Polynomial ℚ} {N : ℕ}
    (hP : ∀ n ≥ N, (Nat.card (X.obj n) : ℚ) = P.eval (n : ℚ)) : P = cardPoly hX :=
  let ⟨N₀, hN₀⟩ := cardPoly_spec hX
  polynomial_eq_of_eventually_eval_nat (N := max N N₀) fun n hn ↦
    (hP n ((le_max_left _ _).trans hn)).symm.trans (hN₀ n ((le_max_right _ _).trans hn))

lemma cardPoly_congr_tailIsoFrom {X : FISet.{u}} {Y : FISet.{v}} {N : ℕ}
    (e : TailIsoFrom N X Y) (hX : X.IsFinitelyGenerated) (hY : Y.IsFinitelyGenerated) :
    cardPoly hX = cardPoly hY :=
  let ⟨N₁, h₁⟩ := cardPoly_spec hX
  cardPoly_eq hY (N := max N N₁) fun n hn ↦
    (e.natCard_eq ((le_max_left _ _).trans hn)).symm ▸ h₁ n ((le_max_right _ _).trans hn)

/-- Formula for `cardPoly` given a Ramos–Speyer–White tail decomposition. -/
theorem cardPoly_eq_sum_quotientTupleCardPoly {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    {N r : ℕ} {d : Fin r → ℕ} {H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))}
    (e : TailIsoFrom N (sigma fun i : Fin r ↦ quotientTuple (d i) (H i)) X) :
    cardPoly hX = ∑ i : Fin r, quotientTupleCardPoly (d i) (H i) :=
  (cardPoly_eq hX (N := N) fun n hn ↦ by
    rw [← e.natCard_eq hn]; exact natCard_sigma_quotientTuple_cast d H n).symm

/-- When the decomposition has $r > 0$ orbits, the degree of `cardPoly` equals $\max_i d_i$ and
its leading coefficient is strictly positive. -/
theorem cardPoly_natDegree_eq_sup {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    {N r : ℕ} (hr : 0 < r) {d : Fin r → ℕ}
    {H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))}
    (e : TailIsoFrom N (sigma fun i : Fin r ↦ quotientTuple (d i) (H i)) X) :
    (cardPoly hX).natDegree = Finset.univ.sup d ∧ 0 < (cardPoly hX).leadingCoeff := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [cardPoly_eq_sum_quotientTupleCardPoly hX e]
  set P := ∑ i : Fin r, quotientTupleCardPoly (d i) (H i)
  have hle : P.natDegree ≤ Finset.univ.sup d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ by
      rw [quotientTupleCardPoly_natDegree]; exact Finset.le_sup (f := d) (Finset.mem_univ i)
  have hpos : 0 < P.coeff (Finset.univ.sup d) := by
    rw [show P.coeff (Finset.univ.sup d) =
        ∑ i : Fin r, (quotientTupleCardPoly (d i) (H i)).coeff (Finset.univ.sup d) by
      simpa only [lcoeff_apply] using map_sum (lcoeff ℚ (Finset.univ.sup d))
        (fun i : Fin r ↦ quotientTupleCardPoly (d i) (H i)) _]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty d
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · rcases eq_or_lt_of_le (Finset.le_sup (f := d) (Finset.mem_univ i)) with heq | hlt
      · rw [← heq, quotientTupleCardPoly_coeff_self]
        exact (div_pos one_pos (card_subgroup_pos_rat (H i))).le
      · rw [quotientTupleCardPoly_coeff_of_gt (d i) (H i) hlt]
    · rw [hi₀, quotientTupleCardPoly_coeff_self]
      exact div_pos one_pos (card_subgroup_pos_rat (H i₀))
  have hdeg : P.natDegree = Finset.univ.sup d :=
    le_antisymm hle (le_natDegree_of_ne_zero hpos.ne')
  exact ⟨hdeg, by rw [leadingCoeff, hdeg]; exact hpos⟩

/-- For any tail decomposition into quotient-tuple orbits, `cardPoly` has degree $\le k$ iff
every orbit degree satisfies $d_i \le k$. -/
theorem cardPoly_natDegree_le_iff_forall_le {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    {N r : ℕ} {d : Fin r → ℕ} {H : ∀ i : Fin r, Subgroup (Equiv.Perm (Fin (d i)))}
    (e : TailIsoFrom N (sigma fun i : Fin r ↦ quotientTuple (d i) (H i)) X) (k : ℕ) :
    (cardPoly hX).natDegree ≤ k ↔ ∀ i : Fin r, d i ≤ k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [cardPoly_eq_sum_quotientTupleCardPoly hX e, Finset.univ_eq_empty, Finset.sum_empty,
      natDegree_zero]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ Nat.zero_le k⟩
  · rw [(cardPoly_natDegree_eq_sup hX hr e).1, Finset.sup_le_iff]
    exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- If $X$ is finitely generated and generated in degree $\le g$, then `cardPoly` has degree
$\le g$. -/
theorem cardPoly_natDegree_le_of_isGeneratedInDegreeLE {X : FISet.{u}} {g : ℕ}
    (hX : X.IsFinitelyGenerated) (hgen : X.IsGeneratedInDegreeLE g) :
    (cardPoly hX).natDegree ≤ g :=
  let ⟨_, _, _, _, hdg, ⟨e⟩⟩ := exists_tailIsoFrom_sigma_quotientTuple_le hX.1 hgen
  (cardPoly_natDegree_le_iff_forall_le hX e g).mpr hdg
end Polynomiality

/-! ### Low-Degree Orbit Classifications ($d \le 2$) -/

section LowDegree
/-- $M(d) / \bot \cong M(d)$ (`orderedTuple d`) for every $d \in \mathbb{N}$. -/
def quotientTupleBotIso (d : ℕ) : Iso (quotientTuple d ⊥) (orderedTuple d) :=
  ⟨fun n ↦ ⟨Quotient.lift _root_.id fun _ _ ⟨_, hσ, hσe⟩ ↦ by
      rw [Subgroup.mem_bot.mp hσ] at hσe; exact hσe,
    Quotient.mk (quotientTupleSetoid d ⊥ n), Quotient.ind fun _ ↦ rfl, fun _ ↦ rfl⟩,
   fun _ ↦ Quotient.ind fun _ ↦ rfl⟩

/-- $M(d) / \top \cong \binom{-}{d}$ (`powersetCard d`) for every $d \in \mathbb{N}$. -/
noncomputable def quotientTupleTopIso (d : ℕ) : Iso (quotientTuple d ⊤) (powersetCard d) where
  objEquiv n := Equiv.ofBijective
    (Quotient.lift (fun e : Fin d ↪ Fin n ↦ (⟨Finset.univ.map e, by simp⟩ :
      (powersetCard d).obj n)) fun e₁ _ ⟨σ, _, hσe⟩ ↦ Subtype.ext <| by
      ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, by rw [← hσe]; change e₁ (σ (σ⁻¹ i)) = a; simp [hi]⟩,
        fun ⟨i, hi⟩ ↦ ⟨σ i, by rw [← hi, ← hσe]; rfl⟩⟩)
    ⟨Quotient.ind₂ fun e₁ e₂ hq ↦ by
      have hfeq : Finset.univ.map e₁ = Finset.univ.map e₂ := congrArg Subtype.val hq
      obtain ⟨σ, hσ⟩ := exists_perm_of_range_eq e₁ e₂ <| by
        ext a; simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using
          Finset.ext_iff.mp hfeq a
      exact Quotient.sound ⟨σ, Subgroup.mem_top σ, hσ⟩,
     fun s ↦ by
      let f : Fin d ≃ s.1 := (Fin.castOrderIso s.2.symm).toEquiv.trans s.1.equivFin.symm
      refine ⟨Quotient.mk (quotientTupleSetoid d ⊤ n)
        (f.toEmbedding.trans (Function.Embedding.subtype _)), Subtype.ext ?_⟩
      ext a; change a ∈ Finset.univ.map _ ↔ a ∈ s.1
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).2,
        fun ha ↦ ⟨f.symm ⟨a, ha⟩, congrArg Subtype.val (f.apply_symm_apply ⟨a, ha⟩)⟩⟩⟩
  naturality f := Quotient.ind fun e ↦ Subtype.ext <| by
    ext a; change a ∈ Finset.univ.map (e.trans f) ↔ a ∈ (Finset.univ.map e).map f
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Every degree-$0$ quotient-tuple $\mathrm{FI}$-set is isomorphic to `const PUnit`. -/
def quotientTupleZeroIso (H : Subgroup (Equiv.Perm (Fin 0))) :
    Iso (quotientTuple 0 H) (const PUnit.{1}) :=
  ⟨fun n ↦ ⟨fun _ ↦ PUnit.unit,
    fun _ ↦ Quotient.mk (quotientTupleSetoid 0 H n) (Fin.castLEEmb (Nat.zero_le n)),
    Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (Function.Embedding.ext fun i ↦ Fin.elim0 i),
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Every degree-$1$ quotient-tuple $\mathrm{FI}$-set is isomorphic to `fin`. -/
def quotientTupleOneIso (H : Subgroup (Equiv.Perm (Fin 1))) : Iso (quotientTuple 1 H) fin :=
  ⟨fun n ↦ ⟨Quotient.lift (fun e : Fin 1 ↪ Fin n ↦ e 0) fun e₁ _ ⟨σ, _, hσe⟩ ↦ by
      rw [← hσe]; exact congrArg e₁ (Subsingleton.elim 0 (σ 0)),
    fun i ↦ Quotient.mk (quotientTupleSetoid 1 H n) ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
    Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (Function.Embedding.ext fun j ↦ by
      rw [Subsingleton.elim j 0]; rfl), fun _ ↦ rfl⟩,
   fun _ ↦ Quotient.ind fun _ ↦ rfl⟩

/-- The symmetric group $\mathfrak{S}_2$ has only two subgroups: $\bot$ and $\top$. -/
theorem subgroup_perm_fin_two_eq_bot_or_top (H : Subgroup (Equiv.Perm (Fin 2))) :
    H = ⊥ ∨ H = ⊤ := by
  have hall : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  by_cases hswap : Equiv.swap (0 : Fin 2) 1 ∈ H
  · exact Or.inr (eq_top_iff.mpr fun σ _ ↦ (hall σ).elim (· ▸ H.one_mem) (· ▸ hswap))
  · exact Or.inl (eq_bot_iff.mpr fun σ hσ ↦
      (hall σ).elim (fun h ↦ h ▸ Subgroup.mem_bot.mpr rfl) (fun h ↦ (hswap (h ▸ hσ)).elim))

/-- Converting a constant-indexed sigma coproduct into a product with `const`. -/
def Iso.sigmaConst (α : Type u) (Y : FISet.{v}) : Iso (sigma fun _ : α ↦ Y) ((const α).prod Y) :=
  ⟨fun n ↦ Equiv.sigmaEquivProd α (Y.obj n), fun _ _ ↦ rfl⟩

/-- Converting a constant-indexed sigma coproduct of `const PUnit` into `const α`. -/
def Iso.sigmaConstUnit (α : Type u) : Iso (sigma fun _ : α ↦ const PUnit.{1}) (const α) :=
  ⟨fun _ ↦ ⟨fun p ↦ p.1, fun a ↦ ⟨a, PUnit.unit⟩, fun ⟨_, PUnit.unit⟩ ↦ rfl, fun _ ↦ rfl⟩,
   fun _ _ ↦ rfl⟩

/-- Functoriality of `sum` on isomorphisms. -/
def Iso.sumCongr {X₁ X₂ Y₁ Y₂ : FISet.{u}} (e₁ : Iso X₁ Y₁) (e₂ : Iso X₂ Y₂) :
    Iso (X₁.sum X₂) (Y₁.sum Y₂) :=
  ⟨fun n ↦ Equiv.sumCongr (e₁.objEquiv n) (e₂.objEquiv n),
   fun f s ↦ match s with
     | Sum.inl a => congrArg Sum.inl (e₁.naturality f a)
     | Sum.inr b => congrArg Sum.inr (e₂.naturality f b)⟩

/-- Reindexing `const α × Y` along a bijection `α ≃ β`. -/
def Iso.prodConstLeft {α β : Type u} (e : α ≃ β) (Y : FISet.{v}) :
    Iso ((const α).prod Y) ((const β).prod Y) :=
  ⟨fun _ ↦ Equiv.prodCongr e (Equiv.refl _), fun _ _ ↦ rfl⟩

/-- Reindexing `const α` along a bijection `α ≃ β`. -/
def Iso.constCongr {α β : Type u} (e : α ≃ β) : Iso (const α) (const β) :=
  ⟨fun _ ↦ e, fun _ _ ↦ rfl⟩

/-- Splitting a `sigma` coproduct along a decidable predicate on the index type. -/
def Iso.sigmaSplit {ι : Type u} (p : ι → Prop) [DecidablePred p] (F : ι → FISet.{v}) :
    Iso (sigma F)
      ((sigma fun i : {i : ι // p i} ↦ F i.1).sum (sigma fun i : {i : ι // ¬ p i} ↦ F i.1)) where
  objEquiv _ :=
    ⟨fun ⟨i, x⟩ ↦ if h : p i then Sum.inl ⟨⟨i, h⟩, x⟩ else Sum.inr ⟨⟨i, h⟩, x⟩,
     fun s ↦ match s with | Sum.inl ⟨i, x⟩ => ⟨i.1, x⟩ | Sum.inr ⟨i, x⟩ => ⟨i.1, x⟩,
     fun ⟨i, _⟩ ↦ by by_cases h : p i <;> simp [h],
     fun s ↦ by rcases s with ⟨⟨i, hi⟩, x⟩ | ⟨⟨i, hi⟩, x⟩ <;> simp [hi]⟩
  naturality f s := by
    rcases s with ⟨i, a⟩
    by_cases h : p i <;>
    · change (if h' : p i then Sum.inl ⟨⟨i, h'⟩, (F i).map f a⟩
        else Sum.inr ⟨⟨i, h'⟩, (F i).map f a⟩) =
        ((sigma fun i : {i : ι // p i} ↦ F i.1).sum (sigma fun i : {i : ι // ¬ p i} ↦ F i.1)).map f
          (if h' : p i then Sum.inl ⟨⟨i, h'⟩, a⟩ else Sum.inr ⟨⟨i, h'⟩, a⟩)
      simp only [h, ↓reduceDIte]; rfl

private def quotientTupleCast {d₁ d₂ : ℕ} (hd : d₁ = d₂) (H : Subgroup (Equiv.Perm (Fin d₁))) :
    Iso (quotientTuple d₁ H) (quotientTuple d₂ (hd ▸ H)) := by subst hd; exact Iso.refl _

private def quotientTupleCon {d : ℕ} {H₁ H₂ : Subgroup (Equiv.Perm (Fin d))} (h : H₁ = H₂) :
    Iso (quotientTuple d H₁) (quotientTuple d H₂) := by subst h; exact Iso.refl _

private noncomputable def sigmaToConstProd {ι : Type} [Finite ι] {F : ι → FISet.{0}} {Y : FISet.{0}}
    (e : ∀ i, Iso (F i) Y) : Iso (sigma F) ((const (Fin (Nat.card ι))).prod Y) :=
  ((Iso.sigmaCongrRight e).trans (Iso.sigmaConst ι Y)).trans
    (Iso.prodConstLeft (Finite.equivFin ι) Y)

private noncomputable def sigmaToConst {ι : Type} [Finite ι] {F : ι → FISet.{0}}
    (e : ∀ i, Iso (F i) (const PUnit.{1})) : Iso (sigma F) (const (Fin (Nat.card ι))) :=
  ((Iso.sigmaCongrRight e).trans (Iso.sigmaConstUnit ι)).trans (Iso.constCongr (Finite.equivFin ι))

/-- **Vertex-linear classification**: every finitely generated $\mathrm{FI}$-set whose cardinality
polynomial has degree $\le 1$ is tail-isomorphic to `(const (Fin c₁) × fin) ⊕ const (Fin c₀)`. -/
theorem exists_tailIsoFrom_linear {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    (hdeg : (cardPoly hX).natDegree ≤ 1) :
    ∃ (N c₁ c₀ : ℕ),
      Nonempty (TailIsoFrom N (((const (Fin c₁)).prod fin).sum (const (Fin c₀))) X) ∧
      ∀ n ≥ N, Nat.card (X.obj n) = c₁ * n + c₀ := by
  classical
  obtain ⟨N, r, d, H, ⟨e⟩⟩ := exists_tailIsoFrom_sigma_quotientTuple hX
  have hd : ∀ i : Fin r, d i ≤ 1 := (cardPoly_natDegree_le_iff_forall_le hX e 1).mp hdeg
  let I₁ := {i : Fin r // d i = 1}; let I₀ := {i : Fin r // ¬ d i = 1}
  let iso₁ := sigmaToConstProd (ι := I₁) fun i ↦
    (quotientTupleCast i.2 (H i.1)).trans (quotientTupleOneIso (i.2 ▸ H i.1))
  let iso₀ := sigmaToConst (ι := I₀) fun i ↦
    have hi0 : d i.1 = 0 := by have := hd i.1; have := i.2; omega
    (quotientTupleCast hi0 (H i.1)).trans (quotientTupleZeroIso (hi0 ▸ H i.1))
  let eTotal := (TailIsoFrom.ofIso N ((Iso.sigmaSplit (fun i : Fin r ↦ d i = 1)
    (fun i ↦ quotientTuple (d i) (H i))).trans (Iso.sumCongr iso₁ iso₀)).symm).trans e
  refine ⟨N, Nat.card I₁, Nat.card I₀, ⟨eTotal⟩, fun n hn ↦ ?_⟩
  have hfc := fun k ↦ (isFiniteDegree_const_iff (Fin k)).mpr inferInstance
  have _ := isFiniteDegree_prod (hfc (Nat.card I₁)) isFiniteDegree_fin n
  have _ := hfc (Nat.card I₀) n
  rw [← eTotal.natCard_eq hn, natCard_sum, natCard_prod, natCard_const, natCard_fin, natCard_const]
  simp

/-- **Vertex-quadratic classification**: every finitely generated $\mathrm{FI}$-set whose
cardinality polynomial has degree $\le 2$ is tail-isomorphic to a disjoint union of `c₁` copies of
`orderedTuple 2`, `c₂` copies of `powersetCard 2`, `c₃` copies of `fin`, and `c₄` copies of
`const PUnit`. -/
theorem exists_tailIsoFrom_quadratic {X : FISet.{u}} (hX : X.IsFinitelyGenerated)
    (hdeg : (cardPoly hX).natDegree ≤ 2) :
    ∃ (N c₁ c₂ c₃ c₄ : ℕ),
      Nonempty (TailIsoFrom N
        ((((const (Fin c₁)).prod (orderedTuple 2)).sum
          ((const (Fin c₂)).prod (powersetCard 2))).sum
         (((const (Fin c₃)).prod fin).sum (const (Fin c₄)))) X) ∧
      ∀ n ≥ N, Nat.card (X.obj n) = c₁ * n.descFactorial 2 + c₂ * n.choose 2 + c₃ * n + c₄ := by
  classical
  obtain ⟨N, r, d, H, ⟨e⟩⟩ := exists_tailIsoFrom_sigma_quotientTuple hX
  have hd : ∀ i : Fin r, d i ≤ 2 := (cardPoly_natDegree_le_iff_forall_le hX e 2).mp hdeg
  let F : Fin r → FISet.{0} := fun i ↦ quotientTuple (d i) (H i)
  let I₂ := {i : Fin r // d i = 2}; let Ilt := {i : Fin r // ¬ d i = 2}
  let pBot : I₂ → Prop := fun i ↦ (i.2 ▸ H i.1) = ⊥
  let I₂bot := {i : I₂ // pBot i}; let I₂top := {i : I₂ // ¬ pBot i}
  let I₁ := {i : Ilt // d i.1 = 1}; let I₀ := {i : Ilt // ¬ d i.1 = 1}
  let iso2bot := sigmaToConstProd (ι := I₂bot) fun i ↦
    (quotientTupleCast i.1.2 (H i.1.1)).trans ((quotientTupleCon i.2).trans (quotientTupleBotIso 2))
  let iso2top := sigmaToConstProd (ι := I₂top) fun i ↦
    (quotientTupleCast i.1.2 (H i.1.1)).trans ((quotientTupleCon
      ((subgroup_perm_fin_two_eq_bot_or_top _).resolve_left i.2)).trans (quotientTupleTopIso 2))
  let iso1 := sigmaToConstProd (ι := I₁) fun i ↦
    (quotientTupleCast i.2 (H i.1.1)).trans (quotientTupleOneIso (i.2 ▸ H i.1.1))
  let iso0 := sigmaToConst (ι := I₀) fun i ↦
    have hi0 : d i.1.1 = 0 := by have := hd i.1.1; have := i.1.2; have := i.2; omega
    (quotientTupleCast hi0 (H i.1.1)).trans (quotientTupleZeroIso (hi0 ▸ H i.1.1))
  let isoAll := (Iso.sigmaSplit (fun i : Fin r ↦ d i = 2) F).trans (Iso.sumCongr
    ((Iso.sigmaSplit pBot (fun i : I₂ ↦ F i.1)).trans (Iso.sumCongr iso2bot iso2top))
    ((Iso.sigmaSplit (fun i : Ilt ↦ d i.1 = 1) (fun i : Ilt ↦ F i.1)).trans
      (Iso.sumCongr iso1 iso0)))
  let eTotal := (TailIsoFrom.ofIso N isoAll.symm).trans e
  refine ⟨N, Nat.card I₂bot, Nat.card I₂top, Nat.card I₁, Nat.card I₀, ⟨eTotal⟩, fun n hn ↦ ?_⟩
  have hfc := fun k ↦ (isFiniteDegree_const_iff (Fin k)).mpr inferInstance
  have h1 := isFiniteDegree_prod (hfc (Nat.card I₂bot)) (isFiniteDegree_orderedTuple 2)
  have h2 := isFiniteDegree_prod (hfc (Nat.card I₂top)) (isFiniteDegree_powersetCard 2)
  have h3 := isFiniteDegree_prod (hfc (Nat.card I₁)) isFiniteDegree_fin
  have _ := h1 n; have _ := h2 n; have _ := h3 n; have _ := hfc (Nat.card I₀) n
  have _ := isFiniteDegree_sum h1 h2 n; have _ := isFiniteDegree_sum h3 (hfc (Nat.card I₀)) n
  rw [← eTotal.natCard_eq hn, natCard_sum, natCard_sum, natCard_sum,
    natCard_prod, natCard_prod, natCard_prod, natCard_const, natCard_const, natCard_const,
    natCard_const, natCard_orderedTuple, natCard_powersetCard, natCard_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; ring
end LowDegree

/-! ### Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- The cardinality polynomial of `fin` is $X$ (degree $1$). -/
theorem cardPoly_fin : cardPoly isFinitelyGenerated_fin = X :=
  (cardPoly_eq isFinitelyGenerated_fin (N := 0) fun n _ ↦ by rw [natCard_fin, eval_X]).symm

/-- The cardinality polynomial of `orderedTuple 2` is $X(X - 1)$ (degree $2$). -/
theorem cardPoly_orderedTuple_two :
    cardPoly (isFinitelyGenerated_orderedTuple 2) = X * (X - 1) :=
  (cardPoly_eq (isFinitelyGenerated_orderedTuple 2) (N := 0) fun n _ ↦ by
    rw [natCard_orderedTuple, ← descPochhammer_eval_eq_descFactorial ℚ n 2,
      descPochhammer_succ_right, descPochhammer_one]; simp).symm

/-- The cardinality polynomial of `powersetCard 2` is $\frac{1}{2} X(X - 1)$ (degree $2$). -/
theorem cardPoly_powersetCard_two :
    cardPoly (isFinitelyGenerated_powersetCard 2) = C (1 / 2 : ℚ) * (X * (X - 1)) := by
  refine (cardPoly_eq (isFinitelyGenerated_powersetCard 2) (N := 0) fun n _ ↦ ?_).symm
  rw [natCard_powersetCard]
  have h1 : (n.descFactorial 2 : ℚ) = 2 * (n.choose 2 : ℚ) := by
    exact_mod_cast (show n.descFactorial 2 = 2 * n.choose 2 by
      simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose n 2)
  have h2 : (n.descFactorial 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    rw [← descPochhammer_eval_eq_descFactorial ℚ n 2, descPochhammer_succ_right,
      descPochhammer_one]; simp
  simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]; linarith

/-- The cardinality polynomial of `collapseAt k` is $1$ (degree $0$), even though `collapseAt k`
is not injective. -/
theorem cardPoly_collapseAt (k : ℕ) : cardPoly (isFinitelyGenerated_collapseAt k) = 1 :=
  (cardPoly_eq (isFinitelyGenerated_collapseAt k) (N := k + 1) fun n hn ↦ by
    have _ : Unique ((collapseAt k).obj n) := ⟨⟨⟨false, fun _ ↦ rfl⟩⟩, fun x ↦ Subtype.ext (x.2 hn)⟩
    rw [Nat.card_unique, Nat.cast_one, eval_one]).symm

/-- `collapseAt k` has strictly $2$ $\mathfrak{S}_k$-orbits in degree $k$ and $1$ orbit in degree
$k + 1$, witnessing strict orbit-count drop prior to stabilization. -/
theorem orbitCount_collapseAt_self_and_succ (k : ℕ) :
    (collapseAt k).orbitCount k = 2 ∧ (collapseAt k).orbitCount (k + 1) = 1 := by
  refine ⟨?_, ?_⟩
  · have htriv : ∀ (σ : Equiv.Perm (Fin k)) (x : (collapseAt k).obj k), σ • x = x := fun σ x ↦
      Subtype.ext <| by
        change ((collapseAt k).map σ.toEmbedding x).1 = x.1; rw [collapseAt_map_val]; simp
    let e : (collapseAt k).orbitType k ≃ Bool :=
      ⟨Quotient.lift (fun x ↦ x.1) fun x _ hxy ↦ by
          obtain ⟨σ, rfl⟩ := (collapseAt k).orbitMk_eq_iff.mp (Quotient.sound hxy); rw [htriv σ x],
       fun b ↦ (collapseAt k).orbitMk ⟨b, fun h ↦ (Nat.lt_irrefl k h).elim⟩,
       Quotient.ind fun _ ↦ congrArg _ (Subtype.ext rfl), fun _ ↦ rfl⟩
    rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  · have _ : Unique ((collapseAt k).obj (k + 1)) :=
      ⟨⟨⟨false, fun _ ↦ rfl⟩⟩, fun x ↦ Subtype.ext (x.2 (Nat.lt_succ_self k))⟩
    have _ : Unique ((collapseAt k).orbitType (k + 1)) :=
      ⟨⟨(collapseAt k).orbitMk default⟩, Quotient.ind fun _ ↦ congrArg _ (Subsingleton.elim _ _)⟩
    rw [orbitCount_def, Nat.card_unique]

/-- The powerset $\mathrm{FI}$-set ($|X_n| = 2^n$) admits no eventual cardinality polynomial
over $\mathbb{Q}$, witnessing that finite generation cannot be dropped in
`existsUnique_card_polynomial_of_isFinitelyGenerated`. -/
theorem not_exists_card_polynomial_powerset :
    ¬ ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N, (Nat.card (powerset.obj n) : ℚ) = P.eval (n : ℚ) := by
  rintro ⟨P, N, hP⟩
  have hQ : P.comp (X + 1) = C (2 : ℚ) * P :=
    polynomial_eq_of_eventually_eval_nat (N := N) fun n hn ↦ by
      rw [eval_comp, eval_add, eval_X, eval_one, eval_mul, eval_C]
      have h1 := hP (n + 1) (hn.trans (Nat.le_succ n)); have h2 := hP n hn
      rw [natCard_powerset] at h1 h2; push_cast at h1 h2; rw [← h1, ← h2, pow_succ']
  have hmon : (X + (1 : Polynomial ℚ)).leadingCoeff = 1 := by
    simpa using (monic_X_add_C (1 : ℚ)).leadingCoeff
  have hlead : (P.comp (X + 1)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by simp), hmon, one_pow, mul_one]
  have hP0 : P = 0 := leadingCoeff_eq_zero.mp <| by
    have : P.leadingCoeff = 2 * P.leadingCoeff :=
      hlead.symm.trans (by rw [hQ, leadingCoeff_mul, leadingCoeff_C])
    linarith
  have hN := hP N (le_refl N); rw [natCard_powerset, hP0, eval_zero] at hN
  have : (0 : ℚ) < ((2 ^ N : ℕ) : ℚ) := Nat.cast_pos.mpr (by positivity)
  linarith
end Witnesses

end FISet
