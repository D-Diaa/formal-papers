module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Simple Hurwitz Numbers, Lambert Differential Polynomials, and Topological Recursion

This module develops the monodromy factorization definition of simple Hurwitz numbers $H_g(\mu)$
with labeled poles over $\infty$, the Lambert differential polynomial basis
$\hat{\xi}_n(t) = \bigl(t^2(t - 1)\frac{d}{dt}\bigr)^n (t - 1)$ and its multivariate tensor product
basis, exact division-free polynomial divided differences, and the canonical published
quasi-polynomiality and topological recursion pillar of Ekedahl–Lando–Shapiro–Vainshtein,
Mulase–Zhang, and Eynard–Mulase–Safnuk.

## Main declarations

- `PaperLib.SimpleHurwitz.ramificationNumber`, `PaperLib.SimpleHurwitz.MonodromyFactorization`,
  `PaperLib.SimpleHurwitz.hurwitzNumber`: Riemann–Hurwitz simple ramification count, labeled-pole
  symmetric group monodromy tuples, and simple Hurwitz numbers $H_g(\mu) \in \mathbb{Q}$.
- `PaperLib.SimpleHurwitz.hurwitzNumber_nonneg`, `PaperLib.SimpleHurwitz.hurwitzNumber_comp_equiv`,
  `PaperLib.SimpleHurwitz.hurwitzNumber_zero_one`, `PaperLib.SimpleHurwitz.hurwitzNumber_zero_two`,
  `PaperLib.SimpleHurwitz.hurwitzNumber_zero_two_ne`,
  `PaperLib.SimpleHurwitz.hurwitzNumber_zero_one_one`,
  `PaperLib.SimpleHurwitz.hurwitzNumber_one_one`, `PaperLib.SimpleHurwitz.hurwitzNumber_one_two`,
  `PaperLib.SimpleHurwitz.hurwitzNumber_zero_one_one_one`: symmetry, nonnegativity, and exact
  low-genus evaluations under standard Lean axioms.
- `PaperLib.SimpleHurwitz.lambertTDeriv`, `PaperLib.SimpleHurwitz.xiHat`,
  `PaperLib.SimpleHurwitz.mvLambertTDeriv`, `PaperLib.SimpleHurwitz.mvLambertTDerivDivX`,
  `PaperLib.SimpleHurwitz.mvXiHatBasis`, `PaperLib.SimpleHurwitz.deleteIdx`,
  `PaperLib.SimpleHurwitz.mvDividedDiff`: Lambert differential operators, polynomial basis, and
  total divided-difference operator, together with degree, double-factorial leading coefficient,
  linear independence, and exact polynomial division identities.
- `PaperLib.SimpleHurwitz.exists_laplacePoly_and_topologicalRecursion`: canonical published
  megatheorem pillar establishing quasi-polynomiality of $H_g(\mu)$, Hodge degree bounds, and
  Mulase–Zhang polynomial topological recursion, with accessors
  `PaperLib.SimpleHurwitz.hurwitzXiCoeff`, `PaperLib.SimpleHurwitz.hurwitzLaplacePoly`, and seed
  evaluations at $(0, 3)$ and $(1, 1)$.

## References

- A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*, Math. Ann. **39**
  (1891), 1–61.
- I. P. Goulden and D. M. Jackson, *Transitive factorisations into transpositions and holomorphic
  mappings on the sphere*, Proc. Amer. Math. Soc. **125** (1997), 51–60.
- T. Ekedahl, S. Lando, M. Shapiro, and A. Vainshtein, *Hurwitz numbers and intersections on
  moduli spaces of curves*, Invent. Math. **146** (2001), 297–327.
- M. Mulase and N. Zhang, *Polynomial recursion formula for linear Hodge integrals*, Commun. Number
  Theory Phys. **4** (2010), 267–293.
- B. Eynard, M. Mulase, and B. Safnuk, *The Laplace transform of the cut-and-join equation and the
  Bouchard–Mariño conjecture on Hurwitz numbers*, Publ. Res. Inst. Math. Sci. **47** (2011),
  629–670.
-/

public section

open scoped Nat Polynomial

namespace PaperLib.SimpleHurwitz

/-! ### 1. Monodromy Tuples and Simple Hurwitz Numbers with Labeled Poles -/

/-- The Riemann–Hurwitz simple ramification count
$r(g, \mu) := 2g - 2 + \sum_{i=0}^{\ell-1} \mu_i + \ell \in \mathbb{Z}$ for a genus-$g$ branched
covering of $\mathbb{P}^1$ with $\ell$ labeled poles of orders $\mu$. -/
@[expose] def ramificationNumber (g : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) : ℤ :=
  2 * (g : ℤ) - 2 + ((∑ i, μ i : ℕ) : ℤ) + (ℓ : ℤ)

theorem ramificationNumber_def (g : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    ramificationNumber g μ = 2 * (g : ℤ) - 2 + ((∑ i, μ i : ℕ) : ℤ) + (ℓ : ℤ) := by rfl

/-- A symmetric-group monodromy factorization tuple for a connected branched covering of
$\mathbb{P}^1$ of degree $d = \sum_i \mu_i$ with $r$ simple finite branch points and $\ell$ labeled
poles of orders $\mu_0, \dots, \mu_{\ell - 1}$ over $\infty$ (Hurwitz 1891; Goulden–Jackson
1997). -/
structure MonodromyFactorization (r : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) where
  /-- Assignment of each sheet in `Fin (∑ i, μ i)` to its incident labeled pole in `Fin ℓ`. -/
  poleAssign : Fin (∑ i, μ i) → Fin ℓ
  /-- Monodromy permutation around $\infty$. -/
  sigmaInf : Equiv.Perm (Fin (∑ i, μ i))
  /-- Monodromy transpositions around the $r$ finite simple branch points. -/
  transpositions : Fin r → Equiv.Perm (Fin (∑ i, μ i))
  /-- Total covering degree is positive. -/
  degree_pos : 0 < ∑ i, μ i
  /-- Every labeled pole has positive order. -/
  part_pos : ∀ i, 0 < μ i
  /-- Each fiber `poleAssign ⁻¹' {i}` has cardinality `μ i`. -/
  card_fiber : ∀ i, (Finset.univ.filter (poleAssign · = i)).card = μ i
  /-- The infinity monodromy preserves each labeled pole fiber. -/
  poleAssign_sigmaInf : ∀ x, poleAssign (sigmaInf x) = poleAssign x
  /-- The infinity monodromy acts as a single transitive cycle on each pole fiber. -/
  isCycleOn_fiber : ∀ i, sigmaInf.IsCycleOn {x | poleAssign x = i}
  /-- Every finite-branch-point monodromy element is a transposition. -/
  isSwap_transpositions : ∀ k, (transpositions k).IsSwap
  /-- Global monodromy product relation $\tau_0 \cdots \tau_{r-1} \sigma_\infty = 1$. -/
  prod_mul_sigmaInf : (List.ofFn transpositions).prod * sigmaInf = 1
  /-- Connectedness of the covering: the monodromy group acts transitively on the $d$ sheets. -/
  isPretransitive :
    MulAction.IsPretransitive
      (Subgroup.closure (Set.range transpositions ∪ {sigmaInf}))
      (Fin (∑ i, μ i))

/-- Extensionality for `MonodromyFactorization`. -/
@[ext]
theorem MonodromyFactorization.ext {r ℓ : ℕ} {μ : Fin ℓ → ℕ} {t₁ t₂ : MonodromyFactorization r μ}
    (hp : t₁.poleAssign = t₂.poleAssign) (hσ : t₁.sigmaInf = t₂.sigmaInf)
    (hτ : t₁.transpositions = t₂.transpositions) : t₁ = t₂ := by
  cases t₁; cases t₂; cases hp; cases hσ; cases hτ; rfl

/-- The simple Hurwitz number $H_g(\mu) \in \mathbb{Q}$ with $\ell$ labeled poles of orders $\mu$,
weighted by inverse automorphism factors and normalized by $1 / r(g, \mu)!$. -/
@[expose] noncomputable def hurwitzNumber (g : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) : ℚ :=
  if (∀ i, 0 < μ i) ∧ 0 ≤ ramificationNumber g μ then
    (Nat.card (MonodromyFactorization (ramificationNumber g μ).toNat μ) : ℚ) /
      (((∑ i, μ i).factorial : ℚ) * ((ramificationNumber g μ).toNat.factorial : ℚ))
  else 0

private theorem sameCycle_fin_iff {d : ℕ} (σ : Equiv.Perm (Fin d)) (x y : Fin d) :
    σ.SameCycle x y ↔ ∃ m ∈ Finset.range d, (σ ^ m) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    let f : Fin (d + 1) → Fin d := fun j ↦ (σ ^ (j : ℕ)) x
    obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hpow : ∃ p, 0 < p ∧ p ≤ d ∧ Function.IsFixedPt (σ ^ p) x := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine ⟨(b : ℕ) - (a : ℕ), by omega, by omega, ?_⟩
        have hb : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ)) := by omega
        have heq : (σ ^ (a : ℕ)) ((σ ^ ((b : ℕ) - (a : ℕ))) x) = (σ ^ (a : ℕ)) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, ← hb]; exact hfab.symm
        exact (σ ^ (a : ℕ)).injective heq
      · refine ⟨(a : ℕ) - (b : ℕ), by omega, by omega, ?_⟩
        have ha : (a : ℕ) = (b : ℕ) + ((a : ℕ) - (b : ℕ)) := by omega
        have heq : (σ ^ (b : ℕ)) ((σ ^ ((a : ℕ) - (b : ℕ))) x) = (σ ^ (b : ℕ)) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, ← ha]; exact hfab
        exact (σ ^ (b : ℕ)).injective heq
    obtain ⟨p, hp_pos, hp_le, hp_fix⟩ := hpow
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    have hmod_nonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (ne_of_gt hpz)
    have hmod_lt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hpz
    refine ⟨(k % (p : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have hdiv : k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) = k := Int.emod_add_mul_ediv k p
    have hq_fix : Function.IsFixedPt ((σ ^ p) ^ (k / (p : ℤ))) x := hp_fix.perm_zpow (k / (p : ℤ))
    calc
      (σ ^ (k % (p : ℤ)).toNat) x = (σ ^ (k % (p : ℤ))) x := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
      _ = (σ ^ (k % (p : ℤ))) (((σ ^ p) ^ (k / (p : ℤ))) x) := by rw [hq_fix.eq]
      _ = (σ ^ k) x := by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast σ p, ← zpow_mul, ← zpow_add, hdiv]
  · rintro ⟨m, _, rfl⟩
    exact ⟨m, by simp⟩

private theorem isCycleOn_fiber_iff {d ℓ : ℕ} {p : Fin d → Fin ℓ}
    {σ : Equiv.Perm (Fin d)} (hpσ : ∀ x, p (σ x) = p x) (i : Fin ℓ) :
    σ.IsCycleOn {x | p x = i} ↔
      ∀ x : Fin d, p x = i → ∀ y : Fin d, p y = i → ∃ m ∈ Finset.range d, (σ ^ m) x = y := by
  have hpσ_inv : ∀ x, p (σ⁻¹ x) = p x := fun x ↦ by simpa using (hpσ (σ⁻¹ x)).symm
  have hbij : Set.BijOn σ {x | p x = i} {x | p x = i} :=
    ⟨fun x hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; rw [hpσ x, hx],
      σ.injective.injOn,
      fun x hx ↦ ⟨σ⁻¹ x, by rw [Set.mem_ofPred_eq] at hx ⊢; rw [hpσ_inv x, hx], by simp⟩⟩
  simp only [Equiv.Perm.IsCycleOn, hbij, true_and, Set.mem_ofPred_eq, sameCycle_fin_iff]

private theorem isPretransitive_closure_iff {X : Type*} [Fintype X] (S : Set (Equiv.Perm X)) :
    MulAction.IsPretransitive (Subgroup.closure S) X ↔
      ∀ A : Finset X, A.Nonempty → (∀ g ∈ S, ∀ x ∈ A, g x ∈ A) → A = Finset.univ := by
  classical
  constructor
  · intro htr A ⟨x₀, hx₀⟩ hA
    let H : Subgroup (Equiv.Perm X) :=
      { carrier := {h | ∀ x ∈ A, h x ∈ A}
        one_mem' := fun x hx ↦ hx
        mul_mem' := fun {a b} ha hb x hx ↦ ha (b x) (hb x hx)
        inv_mem' := by
          intro h hh x hx
          have himg : A.image h = A := Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.mpr hh) (by rw [Finset.card_image_of_injective A h.injective])
          rw [← himg] at hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          simpa using hy }
    have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).2 hA
    ext y
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨⟨g, hg⟩, rfl⟩ := htr.exists_smul_eq x₀ y
    exact hle hg x₀ hx₀
  · intro hinv
    refine ⟨fun x y ↦ ?_⟩
    let A : Finset X := Finset.univ.filter fun z ↦ ∃ h ∈ Subgroup.closure S, h x = z
    have hxA : x ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, Subgroup.one_mem _, rfl⟩
    have hA_inv : ∀ g ∈ S, ∀ z ∈ A, g z ∈ A := by
      intro g hg z hz
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨h, hh, rfl⟩ := hz
      exact ⟨g * h, Subgroup.mul_mem _ (Subgroup.subset_closure hg) hh, rfl⟩
    have hyA : y ∈ A := by rw [hinv A ⟨x, hxA⟩ hA_inv]; exact Finset.mem_univ y
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hyA
    obtain ⟨h, hh, rfl⟩ := hyA
    exact ⟨⟨h, hh⟩, rfl⟩

private theorem isPretransitive_closure_le_three_iff {d : ℕ} (hd : d ≤ 3)
    (S : Set (Equiv.Perm (Fin d))) :
    MulAction.IsPretransitive (Subgroup.closure S) (Fin d) ↔
      d ≤ 1 ∨ ∀ x : Fin d, ¬∀ g ∈ S, g x = x := by
  rw [isPretransitive_closure_iff]
  constructor
  · intro htr
    by_cases hd1 : d ≤ 1
    · exact Or.inl hd1
    · right
      intro x hx
      have huniv : ({x} : Finset (Fin d)) = Finset.univ :=
        htr {x} ⟨x, Finset.mem_singleton_self x⟩ fun g hg y hy ↦ by
          rw [Finset.mem_singleton] at hy ⊢
          rw [hy, hx g hg]
      have hcard := congrArg Finset.card huniv
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
  · rintro (hd1 | hnofix) A ⟨x₀, hx₀⟩ hA
    · ext y
      have hsub : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr hd1
      rw [Subsingleton.elim y x₀]
      simp [hx₀]
    · by_contra hne
      have hcard_pos : 0 < A.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
      have hcard_lt : A.card < d := by
        have hle : A.card ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_card (Finset.subset_univ A)
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        refine lt_of_le_of_ne hle fun heq ↦ hne ?_
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ A) (by simp [heq])
      rcases ( by omega : A.card = 1 ∨ (A.card = 2 ∧ d = 3) ) with hc1 | ⟨hc2, hd3⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
        exact hnofix x fun g hg ↦ Finset.mem_singleton.mp (hA g hg x (Finset.mem_singleton_self x))
      · have hcompl : Aᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hc2, hd3]
        obtain ⟨x, hx_compl⟩ := Finset.card_eq_one.mp hcompl
        refine hnofix x fun g hg ↦ ?_
        have himg : A.image g = A := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr (hA g hg))
          (by rw [Finset.card_image_of_injective A g.injective])
        have hx_notA : x ∉ A := by
          have : x ∈ Aᶜ := by rw [hx_compl]; exact Finset.mem_singleton_self x
          exact Finset.mem_compl.mp this
        have hgx_notA : g x ∉ A := by
          intro hgxA
          rw [← himg] at hgxA
          obtain ⟨y, hyA, hyx⟩ := Finset.mem_image.mp hgxA
          exact hx_notA (g.injective hyx ▸ hyA)
        have hgx_compl : g x ∈ Aᶜ := Finset.mem_compl.mpr hgx_notA
        rw [hx_compl, Finset.mem_singleton] at hgx_compl
        exact hgx_compl

private def swapFinset (d : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun ab : Fin d × Fin d ↦ ab.1 < ab.2).image
    fun ab ↦ Equiv.swap ab.1 ab.2

private theorem mem_swapFinset_iff {d : ℕ} {τ : Equiv.Perm (Fin d)} :
    τ ∈ swapFinset d ↔ τ.IsSwap := by
  simp only [swapFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, ne_of_lt hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, rfl⟩
    · exact ⟨b, a, hgt, Equiv.swap_comm b a⟩

private def validMonodromyPairsLeThree (r : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Finset ((Fin (∑ i, μ i) → Fin ℓ) × (Fin r → Equiv.Perm (Fin (∑ i, μ i)))) :=
  let d := ∑ i, μ i
  let poles : Finset (Fin d → Fin ℓ) :=
    Finset.univ.filter fun p ↦ ∀ i, (Finset.univ.filter (p · = i)).card = μ i
  let transTuples : Finset (Fin r → Equiv.Perm (Fin d)) :=
    (Fintype.piFinset (fun _ : Fin r ↦ swapFinset d)).filter fun τ ↦
      let σ := ((List.ofFn τ).prod)⁻¹
      d ≤ 1 ∨ ∀ x : Fin d, ¬((∀ k, τ k x = x) ∧ σ x = x)
  (poles ×ˢ transTuples).filter fun pq ↦
    let p := pq.1
    let τ := pq.2
    let σ := ((List.ofFn τ).prod)⁻¹
    (0 < d) ∧ (∀ i, 0 < μ i) ∧ (∀ x, p (σ x) = p x) ∧
      ∀ i, ∀ x : Fin d, p x = i → ∀ y : Fin d, p y = i →
        ∃ m ∈ Finset.range d, (σ ^ m) x = y

private def monodromyTupleEquivLeThree (r : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) (hd : ∑ i, μ i ≤ 3) :
    MonodromyFactorization r μ ≃ {pq // pq ∈ validMonodromyPairsLeThree r μ} where
  toFun t := ⟨(t.poleAssign, t.transpositions), by
    have hσ : t.sigmaInf = ((List.ofFn t.transpositions).prod)⁻¹ := by
      calc
        t.sigmaInf = ((List.ofFn t.transpositions).prod)⁻¹ *
            ((List.ofFn t.transpositions).prod * t.sigmaInf) := by simp
        _ = ((List.ofFn t.transpositions).prod)⁻¹ := by rw [t.prod_mul_sigmaInf, mul_one]
    simp only [validMonodromyPairsLeThree, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Fintype.mem_piFinset, mem_swapFinset_iff]
    refine ⟨⟨t.card_fiber, fun k ↦ t.isSwap_transpositions k, ?_⟩,
      t.degree_pos, t.part_pos, ?_, ?_⟩
    · rw [← hσ]
      rcases (isPretransitive_closure_le_three_iff hd
        (Set.range t.transpositions ∪ {t.sigmaInf})).mp t.isPretransitive with hd1 | hnf
      · exact Or.inl hd1
      · refine Or.inr fun x hx ↦ hnf x ?_
        rintro g (⟨k, rfl⟩ | rfl)
        · exact hx.1 k
        · exact hx.2
    · intro x; rw [← hσ]; exact t.poleAssign_sigmaInf x
    · intro i; rw [← hσ]
      exact (isCycleOn_fiber_iff t.poleAssign_sigmaInf i).mp (t.isCycleOn_fiber i)⟩
  invFun pq :=
    let p := pq.1.1
    let τ := pq.1.2
    let σ := ((List.ofFn τ).prod)⁻¹
    have hmem := pq.2
    have hmem' : ((∀ i, (Finset.univ.filter (p · = i)).card = μ i) ∧
        (∀ k, (τ k).IsSwap) ∧ (∑ i, μ i ≤ 1 ∨ ∀ x, ¬((∀ k, τ k x = x) ∧ σ x = x))) ∧
        0 < ∑ i, μ i ∧ (∀ i, 0 < μ i) ∧ (∀ x, p (σ x) = p x) ∧
        (∀ i, ∀ x, p x = i → ∀ y, p y = i → ∃ m ∈ Finset.range (∑ i, μ i), (σ ^ m) x = y) := by
      simpa only [validMonodromyPairsLeThree, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Fintype.mem_piFinset, mem_swapFinset_iff] using hmem
    { poleAssign := p
      sigmaInf := σ
      transpositions := τ
      degree_pos := hmem'.2.1
      part_pos := hmem'.2.2.1
      card_fiber := hmem'.1.1
      poleAssign_sigmaInf := hmem'.2.2.2.1
      isCycleOn_fiber := fun i ↦
        (isCycleOn_fiber_iff hmem'.2.2.2.1 i).mpr (hmem'.2.2.2.2 i)
      isSwap_transpositions := hmem'.1.2.1
      prod_mul_sigmaInf := mul_inv_cancel _
      isPretransitive := (isPretransitive_closure_le_three_iff hd _).mpr <| by
        rcases hmem'.1.2.2 with hd1 | hnf
        · exact Or.inl hd1
        · refine Or.inr fun x hx ↦ hnf x
            ⟨fun k ↦ hx (τ k) (Or.inl ⟨k, rfl⟩), hx σ (Or.inr rfl)⟩ }
  left_inv t := by
    ext x
    · rfl
    · simp only
      have hσ : ((List.ofFn t.transpositions).prod)⁻¹ = t.sigmaInf := by
        calc
          ((List.ofFn t.transpositions).prod)⁻¹ =
              ((List.ofFn t.transpositions).prod)⁻¹ *
                ((List.ofFn t.transpositions).prod * t.sigmaInf) := by
            rw [t.prod_mul_sigmaInf, mul_one]
          _ = t.sigmaInf := by simp
      rw [hσ]
    · rfl
  right_inv pq := by ext <;> rfl

private theorem natCard_monodromyTuple_le_three (r : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ)
    (hd : ∑ i, μ i ≤ 3) :
    Nat.card (MonodromyFactorization r μ) = (validMonodromyPairsLeThree r μ).card := by
  rw [Nat.card_congr (monodromyTupleEquivLeThree r μ hd), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Every simple Hurwitz number $H_g(\mu)$ is nonnegative. -/
theorem hurwitzNumber_nonneg (g : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) : 0 ≤ hurwitzNumber g μ := by
  unfold hurwitzNumber
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · rfl

private theorem permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (c : α ≃ β) (a b : α) : c.permCongr (Equiv.swap a b) = Equiv.swap (c a) (c b) := by
  by_cases hab : a = b
  · subst hab; ext z; simp
  · ext z
    simp only [Equiv.permCongr_apply, Equiv.swap_apply_def]
    by_cases hza : c.symm z = a
    · have hzc : z = c a := by rw [← hza, c.apply_symm_apply]
      simp [hzc]
    · have hzc : z ≠ c a := fun h ↦ hza (by rw [h, c.symm_apply_apply])
      by_cases hzb : c.symm z = b
      · have hzb' : z = c b := by rw [← hzb, c.apply_symm_apply]
        have hba : b ≠ a := Ne.symm hab
        have hcb_ne : c b ≠ c a := c.injective.ne hba
        simp [hzb', hba, hcb_ne]
      · have hzb' : z ≠ c b := fun h ↦ hzb (by rw [h, c.symm_apply_apply])
        simp [hza, hzb, hzb', hzc]

private theorem permCongr_list_prod {α β : Type*} (c : α ≃ β) (L : List (Equiv.Perm α)) :
    (L.map c.permCongr).prod = c.permCongr L.prod := by
  induction L with
  | nil => ext x; simp [Equiv.permCongr_apply]
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    ext x
    simp [Equiv.permCongr_apply]

/-- Simple Hurwitz numbers $H_g(\mu)$ are invariant under arbitrary permutations of the labeled
poles. -/
theorem hurwitzNumber_comp_equiv (g : ℕ) {m ℓ : ℕ} (μ : Fin ℓ → ℕ) (e : Fin m ≃ Fin ℓ) :
    hurwitzNumber g (μ ∘ e) = hurwitzNumber g μ := by
  have hmℓ : m = ℓ := Fintype.card_fin m ▸ Fintype.card_fin ℓ ▸ Fintype.card_congr e
  subst hmℓ
  have hsum : ∑ i, (μ ∘ e) i = ∑ i, μ i := Equiv.sum_comp e μ
  have hram : ramificationNumber g (μ ∘ e) = ramificationNumber g μ := by
    rw [ramificationNumber, ramificationNumber, hsum]
  have hpos : (∀ i, 0 < (μ ∘ e) i) ↔ ∀ i, 0 < μ i :=
    ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩
  unfold hurwitzNumber
  simp only [hram, hpos, hsum]
  split_ifs with h
  · congr 2
    let c : Fin (∑ i, (μ ∘ e) i) ≃ Fin (∑ i, μ i) := finCongr hsum
    refine Nat.card_congr
      { toFun := fun t ↦
          { poleAssign := e ∘ t.poleAssign ∘ c.symm
            sigmaInf := c.permCongr t.sigmaInf
            transpositions := fun k ↦ c.permCongr (t.transpositions k)
            degree_pos := hsum ▸ t.degree_pos
            part_pos := h.1
            card_fiber := fun i ↦ by
              have hcard : (Finset.univ.filter (t.poleAssign · = e.symm i)).card = μ i := by
                simpa using t.card_fiber (e.symm i)
              rw [← hcard]
              refine Finset.card_bij (fun x _ ↦ c.symm x) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.comp_apply] at hx ⊢
                exact e.injective (by simpa using hx)
              · intro x₁ _ x₂ _ hx; exact c.symm.injective hx
              · intro y hy
                refine ⟨c y, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.comp_apply] at hy ⊢
                simp [hy]
            poleAssign_sigmaInf := fun x ↦ by
              simp [Equiv.permCongr_apply, t.poleAssign_sigmaInf]
            isCycleOn_fiber := fun i ↦ by
              rw [isCycleOn_fiber_iff
                (fun x ↦ by simp [Equiv.permCongr_apply, t.poleAssign_sigmaInf])]
              intro x hx y hy
              have hx' : t.poleAssign (c.symm x) = e.symm i := e.injective (by simpa using hx)
              have hy' : t.poleAssign (c.symm y) = e.symm i := e.injective (by simpa using hy)
              obtain ⟨m, hm, hpow⟩ := (isCycleOn_fiber_iff
                t.poleAssign_sigmaInf (e.symm i)).mp (t.isCycleOn_fiber (e.symm i))
                (c.symm x) hx' (c.symm y) hy'
              refine ⟨m, hsum ▸ hm, ?_⟩
              have hconj : ∀ n : ℕ, (c.permCongr t.sigmaInf ^ n) x =
                  c ((t.sigmaInf ^ n) (c.symm x)) := by
                intro n
                induction n with
                | zero => simp
                | succ n ih => simp [pow_succ', ih, Equiv.permCongr_apply]
              rw [hconj, hpow, c.apply_symm_apply]
            isSwap_transpositions := fun k ↦ by
              obtain ⟨a, b, hab, hswap⟩ := t.isSwap_transpositions k
              exact ⟨c a, c b, c.injective.ne hab, by rw [hswap, permCongr_swap_eq]⟩
            prod_mul_sigmaInf := by
              have hof : List.ofFn (fun k ↦ c.permCongr (t.transpositions k)) =
                  (List.ofFn t.transpositions).map c.permCongr := by
                rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
                rfl
              rw [hof, permCongr_list_prod]
              ext x : 1
              have h1 := congrArg (fun g ↦ g (c.symm x)) t.prod_mul_sigmaInf
              simpa [Equiv.permCongr_apply] using congrArg c h1
            isPretransitive := by
              rw [isPretransitive_closure_iff]
              intro A ⟨x₀, hx₀⟩ hA
              let B : Finset (Fin (∑ i, (μ ∘ e) i)) := A.map c.symm.toEmbedding
              have hB : B = Finset.univ := by
                refine (isPretransitive_closure_iff _).mp t.isPretransitive B
                  ⟨c.symm x₀, Finset.mem_map.mpr ⟨x₀, hx₀, rfl⟩⟩ ?_
                rintro g (⟨k, rfl⟩ | rfl) z hz
                · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
                  refine Finset.mem_map.mpr ⟨(c.permCongr (t.transpositions k)) w,
                    hA _ (Or.inl ⟨k, rfl⟩) w hw, by simp [Equiv.permCongr_apply]⟩
                · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
                  refine Finset.mem_map.mpr ⟨(c.permCongr t.sigmaInf) w,
                    hA _ (Or.inr rfl) w hw, by simp [Equiv.permCongr_apply]⟩
              ext y
              simp only [Finset.mem_univ, iff_true]
              have hyB : c.symm y ∈ B := hB ▸ Finset.mem_univ _
              obtain ⟨w, hw, hwy⟩ := Finset.mem_map.mp hyB
              exact (c.symm.injective hwy) ▸ hw }
        invFun := fun t ↦
          { poleAssign := e.symm ∘ t.poleAssign ∘ c
            sigmaInf := c.symm.permCongr t.sigmaInf
            transpositions := fun k ↦ c.symm.permCongr (t.transpositions k)
            degree_pos := hsum.symm ▸ t.degree_pos
            part_pos := hpos.mpr h.1
            card_fiber := fun i ↦ by
              have hcard := t.card_fiber (e i)
              rw [Function.comp_apply, ← hcard]
              refine Finset.card_bij (fun x _ ↦ c x) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.comp_apply] at hx ⊢
                exact e.symm.injective (by simpa using hx)
              · intro x₁ _ x₂ _ hx; exact c.injective hx
              · intro y hy
                refine ⟨c.symm y, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.comp_apply] at hy ⊢
                simp [hy]
            poleAssign_sigmaInf := fun x ↦ by
              simp [Equiv.permCongr_apply, t.poleAssign_sigmaInf]
            isCycleOn_fiber := fun i ↦ by
              rw [isCycleOn_fiber_iff
                (fun x ↦ by simp [Equiv.permCongr_apply, t.poleAssign_sigmaInf])]
              intro x hx y hy
              have hx' : t.poleAssign (c x) = e i := e.symm.injective (by simpa using hx)
              have hy' : t.poleAssign (c y) = e i := e.symm.injective (by simpa using hy)
              obtain ⟨m, hm, hpow⟩ := (isCycleOn_fiber_iff
                t.poleAssign_sigmaInf (e i)).mp (t.isCycleOn_fiber (e i))
                (c x) hx' (c y) hy'
              refine ⟨m, hsum.symm ▸ hm, ?_⟩
              have hconj : ∀ n : ℕ, (c.symm.permCongr t.sigmaInf ^ n) x =
                  c.symm ((t.sigmaInf ^ n) (c x)) := by
                intro n
                induction n with
                | zero => simp
                | succ n ih => simp [pow_succ', ih, Equiv.permCongr_apply]
              rw [hconj, hpow, c.symm_apply_apply]
            isSwap_transpositions := fun k ↦ by
              obtain ⟨a, b, hab, hswap⟩ := t.isSwap_transpositions k
              exact ⟨c.symm a, c.symm b, c.symm.injective.ne hab,
                by rw [hswap, permCongr_swap_eq]⟩
            prod_mul_sigmaInf := by
              have hof : List.ofFn (fun k ↦ c.symm.permCongr (t.transpositions k)) =
                  (List.ofFn t.transpositions).map c.symm.permCongr := by
                rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
                rfl
              rw [hof, permCongr_list_prod]
              ext x : 1
              have h1 := congrArg (fun g ↦ g (c x)) t.prod_mul_sigmaInf
              simpa [Equiv.permCongr_apply] using congrArg c.symm h1
            isPretransitive := by
              rw [isPretransitive_closure_iff]
              intro A ⟨x₀, hx₀⟩ hA
              let B : Finset (Fin (∑ i, μ i)) := A.map c.toEmbedding
              have hB : B = Finset.univ := by
                refine (isPretransitive_closure_iff _).mp t.isPretransitive B
                  ⟨c x₀, Finset.mem_map.mpr ⟨x₀, hx₀, rfl⟩⟩ ?_
                rintro g (⟨k, rfl⟩ | rfl) z hz
                · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
                  refine Finset.mem_map.mpr ⟨(c.symm.permCongr (t.transpositions k)) w,
                    hA _ (Or.inl ⟨k, rfl⟩) w hw, by simp [Equiv.permCongr_apply]⟩
                · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
                  refine Finset.mem_map.mpr ⟨(c.symm.permCongr t.sigmaInf) w,
                    hA _ (Or.inr rfl) w hw, by simp [Equiv.permCongr_apply]⟩
              ext y
              simp only [Finset.mem_univ, iff_true]
              have hyB : c y ∈ B := hB ▸ Finset.mem_univ _
              obtain ⟨w, hw, hwy⟩ := Finset.mem_map.mp hyB
              exact (c.injective hwy) ▸ hw }
        left_inv := fun t ↦ by ext x <;> simp [Equiv.permCongr_apply]
        right_inv := fun t ↦ by ext x <;> simp [Equiv.permCongr_apply] }
  · rfl

/-- Exact evaluation $H_0(1) = 1$ (degree-$1$ isomorphism $\mathbb{P}^1 \to \mathbb{P}^1$). -/
theorem hurwitzNumber_zero_one : hurwitzNumber 0 ![1] = 1 := by
  have hcond : (∀ i : Fin 1, 0 < (![1] : Fin 1 → ℕ) i) ∧ 0 ≤ ramificationNumber 0 ![1] := by
    decide
  have hcard : (validMonodromyPairsLeThree 0 ![1]).card = 1 := by decide
  have hr : (ramificationNumber 0 ![1]).toNat = 0 := by decide
  have hd : (∑ i : Fin 1, (![1] : Fin 1 → ℕ) i) = 1 := by decide
  have hd3 : (∑ i : Fin 1, (![1] : Fin 1 → ℕ) i) ≤ 3 := by decide
  unfold hurwitzNumber
  split_ifs with h
  · rw [natCard_monodromyTuple_le_three _ _ hd3, hr, hcard, hd]
    simp only [Nat.factorial]
    norm_num
  · exact absurd hcond h

/-- Exact evaluation $H_0(2) = 1 / 2$, accounting for the order-$2$ automorphism group of
$z \mapsto z^2$ on $\mathbb{P}^1$ ($d^{d - 2} / d!$ at $d = 2$). -/
theorem hurwitzNumber_zero_two : hurwitzNumber 0 ![2] = 1 / 2 := by
  have hcond : (∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i) ∧ 0 ≤ ramificationNumber 0 ![2] := by
    decide
  have hcard : (validMonodromyPairsLeThree 1 ![2]).card = 1 := by decide
  have hr : (ramificationNumber 0 ![2]).toNat = 1 := by decide
  have hd : (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) = 2 := by decide
  have hd3 : (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) ≤ 3 := by decide
  unfold hurwitzNumber
  split_ifs with h
  · rw [natCard_monodromyTuple_le_three _ _ hd3, hr, hcard, hd]
    simp only [Nat.factorial]
    norm_num
  · exact absurd hcond h

/-- Sharpness witness distinguishing $H_0(2) = 1 / 2 = 2^{2 - 2} / 2!$ from the rooted-tree weight
$2^{2 - 1} / 2! = 1$. -/
theorem hurwitzNumber_zero_two_ne :
    hurwitzNumber 0 ![2] ≠ (2 : ℚ) ^ (2 - 1) / (Nat.factorial 2 : ℚ) := by
  rw [hurwitzNumber_zero_two]
  simp only [Nat.factorial]
  norm_num

/-- Exact evaluation $H_0(1, 1) = 1 / 2$ (degree-$2$ covering $\mathbb{P}^1 \to \mathbb{P}^1$ with
two labeled simple poles over $\infty$). -/
theorem hurwitzNumber_zero_one_one : hurwitzNumber 0 ![1, 1] = 1 / 2 := by
  have hcond :
      (∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i) ∧ 0 ≤ ramificationNumber 0 ![1, 1] := by decide
  have hcard : (validMonodromyPairsLeThree 2 ![1, 1]).card = 2 := by decide
  have hr : (ramificationNumber 0 ![1, 1]).toNat = 2 := by decide
  have hd : (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) = 2 := by decide
  have hd3 : (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) ≤ 3 := by decide
  unfold hurwitzNumber
  split_ifs with h
  · rw [natCard_monodromyTuple_le_three _ _ hd3, hr, hcard, hd]
    simp only [Nat.factorial]
    norm_num
  · exact absurd hcond h

/-- Exact evaluation $H_1(1) = 0$ (no degree-$1$ genus-$1$ branched covering of $\mathbb{P}^1$
exists, as $\mathfrak{S}_1$ contains no transpositions). -/
theorem hurwitzNumber_one_one : hurwitzNumber 1 ![1] = 0 := by
  have hcond : (∀ i : Fin 1, 0 < (![1] : Fin 1 → ℕ) i) ∧ 0 ≤ ramificationNumber 1 ![1] := by
    decide
  have hcard : (validMonodromyPairsLeThree 2 ![1]).card = 0 := by decide
  have hr : (ramificationNumber 1 ![1]).toNat = 2 := by decide
  have hd3 : (∑ i : Fin 1, (![1] : Fin 1 → ℕ) i) ≤ 3 := by decide
  unfold hurwitzNumber
  split_ifs with h
  · rw [natCard_monodromyTuple_le_three _ _ hd3, hr, hcard]
    norm_num
  · exact absurd hcond h

/-- Exact evaluation $H_1(2) = 1 / 12$ (hyperelliptic genus-$1$ degree-$2$ covering branched at $4$
points: $3$ finite simple branch points and $1$ double pole at $\infty$). -/
theorem hurwitzNumber_one_two : hurwitzNumber 1 ![2] = 1 / 12 := by
  have hcond : (∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i) ∧ 0 ≤ ramificationNumber 1 ![2] := by
    decide
  have hcard : (validMonodromyPairsLeThree 3 ![2]).card = 1 := by decide
  have hr : (ramificationNumber 1 ![2]).toNat = 3 := by decide
  have hd : (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) = 2 := by decide
  have hd3 : (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) ≤ 3 := by decide
  unfold hurwitzNumber
  split_ifs with h
  · rw [natCard_monodromyTuple_le_three _ _ hd3, hr, hcard, hd]
    simp only [Nat.factorial]
    norm_num
  · exact absurd hcond h

private def sym3Swap : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 1 2

private def sym3SwapInv (τ : Equiv.Perm (Fin 3)) : Fin 3 :=
  if τ = Equiv.swap 0 1 then 0 else if τ = Equiv.swap 0 2 then 1 else 2

private theorem sym3SwapInv_sym3Swap : ∀ s : Fin 3, sym3SwapInv (sym3Swap s) = s := by decide

private theorem sym3Swap_sym3SwapInv :
    ∀ τ : Equiv.Perm (Fin 3), τ ∈ swapFinset 3 → sym3Swap (sym3SwapInv τ) = τ := by decide

/-- Exact evaluation $H_0(1, 1, 1) = 1$ (three-pointed genus-$0$ seed $H_0(1, 1, 1) = 1$). -/
theorem hurwitzNumber_zero_one_one_one : hurwitzNumber 0 ![1, 1, 1] = 1 := by
  have hcond :
      (∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) i) ∧ 0 ≤ ramificationNumber 0 ![1, 1, 1] := by
    decide
  have hr : (ramificationNumber 0 ![1, 1, 1]).toNat = 4 := by decide
  have hd : (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i) = 3 := by decide
  let validFourSwaps : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
    ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun q ↦
      let τ0 := sym3Swap q.1.1
      let τ1 := sym3Swap q.1.2
      let τ2 := sym3Swap q.2.1
      let τ3 := sym3Swap q.2.2
      τ0 * τ1 * τ2 * τ3 = 1 ∧
        ∀ x : Fin 3, ¬(τ0 x = x ∧ τ1 x = x ∧ τ2 x = x ∧ τ3 x = x)
  have hswaps_card : validFourSwaps.card = 24 := by decide
  have hpoles_card : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
  have hbij : MonodromyFactorization 4 ![1, 1, 1] ≃
      Equiv.Perm (Fin 3) × {q // q ∈ validFourSwaps} := by
    let c : Fin (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i) ≃ Fin 3 := finCongr hd
    refine (monodromyTupleEquivLeThree 4 ![1, 1, 1] (by rw [hd])).trans ?_
    refine
      { toFun := fun pq ↦
          let p3 : Fin 3 → Fin 3 := pq.1.1 ∘ c.symm
          let τ3 : Fin 4 → Equiv.Perm (Fin 3) := fun k ↦ c.permCongr (pq.1.2 k)
          let s : Fin 4 → Fin 3 := fun k ↦ sym3SwapInv (τ3 k)
          have hmem := pq.2
          have hmem' : ((∀ i : Fin 3, (Finset.univ.filter (pq.1.1 · = i)).card = ![1, 1, 1] i) ∧
              (∀ k : Fin 4, (pq.1.2 k).IsSwap) ∧
              (∑ i, (![1, 1, 1] : Fin 3 → ℕ) i ≤ 1 ∨
                ∀ x, ¬((∀ k, pq.1.2 k x = x) ∧ ((List.ofFn pq.1.2).prod)⁻¹ x = x))) ∧
              0 < ∑ i, (![1, 1, 1] : Fin 3 → ℕ) i ∧ (∀ i, 0 < (![1, 1, 1] : Fin 3 → ℕ) i) ∧
              (∀ x, pq.1.1 (((List.ofFn pq.1.2).prod)⁻¹ x) = pq.1.1 x) ∧
              ∀ i x, pq.1.1 x = i → ∀ y, pq.1.1 y = i →
                ∃ m ∈ Finset.range (∑ i, (![1, 1, 1] : Fin 3 → ℕ) i),
                  (((List.ofFn pq.1.2).prod)⁻¹ ^ m) x = y := by
            simpa only [validMonodromyPairsLeThree, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and, Fintype.mem_piFinset, mem_swapFinset_iff] using hmem
          have hp_surj : Function.Surjective p3 := fun i ↦ by
            have hpos : 0 < (Finset.univ.filter (pq.1.1 · = i)).card := by
              rw [hmem'.1.1 i]; fin_cases i <;> decide
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            exact ⟨c x, by simp [p3, (Finset.mem_filter.mp hx).2]⟩
          have hp_bij : Function.Bijective p3 := Finite.surjective_iff_bijective.mp hp_surj
          have hσ1 : ((List.ofFn pq.1.2).prod)⁻¹ = 1 := by
            refine Equiv.ext fun x ↦ ?_
            have hinj : Function.Injective pq.1.1 := fun a b hab ↦
              c.injective (hp_bij.1 (by simp [p3, hab]))
            exact hinj (hmem'.2.2.2.1 x)
          have hs : ∀ k : Fin 4, sym3Swap (s k) = τ3 k := fun k ↦ by
            refine sym3Swap_sym3SwapInv (τ3 k) (mem_swapFinset_iff.mpr ?_)
            obtain ⟨a, b, hab, hsw⟩ := hmem'.1.2.1 k
            exact ⟨c a, c b, c.injective.ne hab, by simp [τ3, hsw, permCongr_swap_eq]⟩
          (Equiv.ofBijective p3 hp_bij, ⟨((s 0, s 1), (s 2, s 3)), by
            simp only [validFourSwaps, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and, hs]
            refine ⟨?_, ?_⟩
            · have hprod1 : (List.ofFn pq.1.2).prod = 1 := inv_eq_one.mp hσ1
              have hof : List.ofFn τ3 = (List.ofFn pq.1.2).map c.permCongr := by
                rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
              have hprod3 : (List.ofFn τ3).prod = 1 := by
                rw [hof, permCongr_list_prod, hprod1]
                ext z; simp [Equiv.permCongr_apply]
              simpa [List.ofFn_succ, mul_assoc] using hprod3
            · intro x hx
              rcases hmem'.1.2.2 with hd1 | hnf
              · rw [hd] at hd1; omega
              · refine hnf (c.symm x) ⟨fun k ↦ ?_, by rw [hσ1]; rfl⟩
                have hk : τ3 k x = x := by fin_cases k <;> simp [hx]
                simpa [τ3, Equiv.permCongr_apply] using congrArg c.symm hk⟩)
        invFun := fun eqq ↦
          let perm := eqq.1
          let q := eqq.2.1
          let p : Fin (∑ i, (![1, 1, 1] : Fin 3 → ℕ) i) → Fin 3 := perm ∘ c
          let s : Fin 4 → Fin 3 := ![q.1.1, q.1.2, q.2.1, q.2.2]
          let τ : Fin 4 → Equiv.Perm (Fin (∑ i, (![1, 1, 1] : Fin 3 → ℕ) i)) :=
            fun k ↦ c.symm.permCongr (sym3Swap (s k))
          ⟨(p, τ), by
            have hq := eqq.2.2
            simp only [validFourSwaps, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and] at hq
            have hprod3 : (List.ofFn fun k ↦ sym3Swap (s k)).prod = 1 := by
              simpa [s, List.ofFn_succ, mul_assoc] using hq.1
            have hprod : (List.ofFn τ).prod = 1 := by
              have hof : List.ofFn τ = (List.ofFn fun k ↦ sym3Swap (s k)).map c.symm.permCongr := by
                rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
              rw [hof, permCongr_list_prod, hprod3]
              ext z; simp [Equiv.permCongr_apply]
            have hσ1 : ((List.ofFn τ).prod)⁻¹ = 1 := by rw [hprod, inv_one]
            simp only [validMonodromyPairsLeThree, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and, Fintype.mem_piFinset, mem_swapFinset_iff, hσ1]
            refine ⟨⟨?_, ?_, ?_⟩, by rw [hd]; omega, by decide, fun x ↦ rfl, ?_⟩
            · intro i
              have hi1 : (![1, 1, 1] : Fin 3 → ℕ) i = 1 := by fin_cases i <;> rfl
              rw [hi1, Finset.card_eq_one]
              refine ⟨c.symm (perm.symm i), ?_⟩
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, p,
                Function.comp_apply]
              exact ⟨fun hx ↦ by rw [← hx]; simp, fun hx ↦ by rw [hx]; simp⟩
            · intro k
              have hmem3 : sym3Swap (s k) ∈ swapFinset 3 := by
                generalize s k = u; fin_cases u <;> decide
              obtain ⟨a, b, hab, hsw⟩ := mem_swapFinset_iff.mp hmem3
              exact ⟨c.symm a, c.symm b, c.symm.injective.ne hab,
                by simp [τ, hsw, permCongr_swap_eq]⟩
            · refine Or.inr fun x hx ↦ hq.2 (c x) ?_
              have hk : ∀ k : Fin 4, sym3Swap (s k) (c x) = c x := fun k ↦ by
                have := congrArg c (hx.1 k)
                simpa [τ, Equiv.permCongr_apply] using this
              exact ⟨hk 0, hk 1, hk 2, hk 3⟩
            · intro i x hx y hy
              have hxy : x = y := c.injective (perm.injective (hx.trans hy.symm))
              subst hxy
              exact ⟨0, by rw [hd]; decide, rfl⟩⟩
        left_inv := fun pq ↦ by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · funext x; simp
          · have hs_eq : ∀ k : Fin 4, sym3Swap (sym3SwapInv (c.permCongr (pq.1.2 k))) =
                c.permCongr (pq.1.2 k) := fun k ↦ by
              have hmem' : (pq.1.2 k).IsSwap := by
                have hmem := pq.2
                simp only [validMonodromyPairsLeThree, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_univ, true_and, Fintype.mem_piFinset, mem_swapFinset_iff] at hmem
                exact hmem.1.2.1 k
              obtain ⟨a, b, hab, hsw⟩ := hmem'
              exact sym3Swap_sym3SwapInv _ (mem_swapFinset_iff.mpr
                ⟨c a, c b, c.injective.ne hab, by simp [hsw, permCongr_swap_eq]⟩)
            funext k
            fin_cases k <;>
              · ext x; simp [hs_eq, Equiv.permCongr_apply]
        right_inv := fun eqq ↦ by
          refine Prod.ext ?_ (Subtype.ext ?_)
          · ext x; simp
          · have hconj : ∀ u : Fin 3,
                c.permCongr (c.symm.permCongr (sym3Swap u)) = sym3Swap u := fun u ↦ by
              ext z; simp [Equiv.permCongr_apply]
            refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
              simp [hconj, sym3SwapInv_sym3Swap] }
  unfold hurwitzNumber
  split_ifs with h
  · have hnat : Nat.card (MonodromyFactorization 4 ![1, 1, 1]) = 144 := by
      rw [Nat.card_congr hbij, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, hswaps_card]
      change (Finset.univ : Finset (Equiv.Perm (Fin 3))).card * 24 = 144
      rw [hpoles_card]
    rw [hr, hnat, hd]
    simp only [Nat.factorial]
    norm_num
  · exact absurd hcond h

/-! ### 2. Lambert Differential Polynomials and Exact Divided Differences -/

/-- The univariate Lambert differential operator $D(p) := t^2(t - 1) p'(t)$ on $\mathbb{Q}[t]$. -/
noncomputable def lambertTDeriv : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := Polynomial.X ^ 2 * (Polynomial.X - 1) * Polynomial.derivative p
  map_add' p q := by simp [mul_add]
  map_smul' r p := by simp [Algebra.smul_def]; ring

@[simp]
theorem lambertTDeriv_apply (p : ℚ[X]) :
    lambertTDeriv p = Polynomial.X ^ 2 * (Polynomial.X - 1) * Polynomial.derivative p := by rfl

/-- The $n$-th Lambert differential polynomial
$\hat{\xi}_n(t) := \bigl(t^2(t - 1)\frac{d}{dt}\bigr)^n (t - 1) \in \mathbb{Q}[t]$. -/
noncomputable def xiHat (n : ℕ) : ℚ[X] :=
  (lambertTDeriv ^[n]) (Polynomial.X - 1)

@[simp]
theorem xiHat_zero : xiHat 0 = Polynomial.X - 1 := by rfl

theorem xiHat_succ (n : ℕ) : xiHat (n + 1) = lambertTDeriv (xiHat n) :=
  Function.iterate_succ_apply' lambertTDeriv n (Polynomial.X - 1)

theorem xiHat_one : xiHat 1 = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
  rw [xiHat_succ, xiHat_zero, lambertTDeriv_apply]
  simp
  ring

theorem coeff_lambertTDeriv_zero (p : ℚ[X]) : (lambertTDeriv p).coeff 0 = 0 := by
  have h : lambertTDeriv p = Polynomial.X ^ 3 * Polynomial.derivative p -
      Polynomial.X ^ 2 * Polynomial.derivative p := by rw [lambertTDeriv_apply]; ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp

theorem coeff_lambertTDeriv_one (p : ℚ[X]) : (lambertTDeriv p).coeff 1 = 0 := by
  have h : lambertTDeriv p = Polynomial.X ^ 3 * Polynomial.derivative p -
      Polynomial.X ^ 2 * Polynomial.derivative p := by rw [lambertTDeriv_apply]; ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp

theorem coeff_lambertTDeriv_two (p : ℚ[X]) : (lambertTDeriv p).coeff 2 = -p.coeff 1 := by
  have h : lambertTDeriv p = Polynomial.X ^ 3 * Polynomial.derivative p -
      Polynomial.X ^ 2 * Polynomial.derivative p := by rw [lambertTDeriv_apply]; ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_derivative]

theorem coeff_lambertTDeriv_add_three (p : ℚ[X]) (m : ℕ) :
    (lambertTDeriv p).coeff (m + 3) =
      (m + 1 : ℚ) * p.coeff (m + 1) - (m + 2 : ℚ) * p.coeff (m + 2) := by
  have h : lambertTDeriv p = Polynomial.X ^ 3 * Polynomial.derivative p -
      Polynomial.X ^ 2 * Polynomial.derivative p := by rw [lambertTDeriv_apply]; ring
  have hm2 : m + 3 = (m + 1) + 2 := by omega
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul, hm2, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  push_cast
  ring

private theorem coeff_xiHat_top_and_above (n : ℕ) :
    (xiHat n).coeff (2 * n + 1) = ((2 * n - 1)‼ : ℚ) ∧
      ∀ k, 2 * n + 1 < k → (xiHat n).coeff k = 0 := by
  induction n with
  | zero =>
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simp [xiHat_zero, Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [xiHat_zero, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
      have hk1 : 1 ≠ k := by omega
      have hk0 : k ≠ 0 := by omega
      simp [hk1, hk0]
  | succ n ih =>
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have idx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [xiHat_succ, idx, coeff_lambertTDeriv_add_three, ih.1, ih.2 (2 * n + 2) (by omega),
        mul_zero, sub_zero]
      have hdf : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
        simpa [Nat.mul_add] using Nat.doubleFactorial_add_one (2 * n)
      rw [hdf]
      push_cast
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [xiHat_succ, coeff_lambertTDeriv_add_three, ih.2 (m + 1) (by omega),
        ih.2 (m + 2) (by omega)]
      ring

/-- Every Lambert differential polynomial $\hat{\xi}_n(t)$ has degree $2n + 1$. -/
@[simp]
theorem natDegree_xiHat (n : ℕ) : (xiHat n).natDegree = 2 * n + 1 := by
  obtain ⟨htop, habove⟩ := coeff_xiHat_top_and_above n
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr habove) ?_
  rw [htop]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _))

/-- The leading coefficient of $\hat{\xi}_n(t)$ is $(2n - 1)!!$ (with $(-1)!! = 1$ at $n = 0$). -/
@[simp]
theorem leadingCoeff_xiHat (n : ℕ) : (xiHat n).leadingCoeff = ((2 * n - 1)‼ : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_xiHat, (coeff_xiHat_top_and_above n).1]

/-- The univariate Lambert polynomial family $\{\hat{\xi}_n\}_{n \in \mathbb{N}}$ is
$\mathbb{Q}$-linearly independent in $\mathbb{Q}[t]$. -/
theorem linearIndependent_xiHat : LinearIndependent ℚ xiHat := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  obtain ⟨n₀, hn₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨n, hn_mem, hn_max⟩ := l.support.exists_max_image id ⟨n₀, hn₀⟩
  have hcoeff : (Finsupp.linearCombination ℚ xiHat l).coeff (2 * n + 1) =
      l n * ((2 * n - 1)‼ : ℚ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single n]
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, (coeff_xiHat_top_and_above n).1]
    · intro m hm hmn
      have hlt : m < n := lt_of_le_of_ne (hn_max m hm) hmn
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        (coeff_xiHat_top_and_above m).2 _ (by omega), mul_zero]
    · intro hn_not; exact absurd hn_mem hn_not
  rw [hl, Polynomial.coeff_zero] at hcoeff
  have hdf : ((2 * n - 1)‼ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _))
  exact (Finsupp.mem_support_iff.mp hn_mem) ((mul_eq_zero.mp hcoeff.symm).resolve_right hdf)

/-- Multivariate Lambert differential operator
$D_i(P) := t_i^2(t_i - 1) \frac{\partial P}{\partial t_i}$ on
$\mathbb{Q}[t_0, \dots, t_{\ell - 1}]$. -/
noncomputable def mvLambertTDeriv {ℓ : ℕ} (i : Fin ℓ) :
    MvPolynomial (Fin ℓ) ℚ →ₗ[ℚ] MvPolynomial (Fin ℓ) ℚ where
  toFun P := MvPolynomial.X i ^ 2 * (MvPolynomial.X i - 1) * MvPolynomial.pderiv i P
  map_add' P Q := by simp [mul_add]
  map_smul' r P := by simp [Algebra.smul_def]; ring

@[simp]
theorem mvLambertTDeriv_apply {ℓ : ℕ} (i : Fin ℓ) (P : MvPolynomial (Fin ℓ) ℚ) :
    mvLambertTDeriv i P =
      MvPolynomial.X i ^ 2 * (MvPolynomial.X i - 1) * MvPolynomial.pderiv i P := by rfl

/-- Exact polynomial operator $\widetilde{D}_i(P) := t_i(t_i - 1) \frac{\partial P}{\partial t_i}$
representing $\frac{1}{t_i} D_i(P)$ without division. -/
noncomputable def mvLambertTDerivDivX {ℓ : ℕ} (i : Fin ℓ) :
    MvPolynomial (Fin ℓ) ℚ →ₗ[ℚ] MvPolynomial (Fin ℓ) ℚ where
  toFun P := MvPolynomial.X i * (MvPolynomial.X i - 1) * MvPolynomial.pderiv i P
  map_add' P Q := by simp [mul_add]
  map_smul' r P := by simp [Algebra.smul_def]; ring

@[simp]
theorem mvLambertTDerivDivX_apply {ℓ : ℕ} (i : Fin ℓ) (P : MvPolynomial (Fin ℓ) ℚ) :
    mvLambertTDerivDivX i P =
      MvPolynomial.X i * (MvPolynomial.X i - 1) * MvPolynomial.pderiv i P := by rfl

/-- Multiplying $\widetilde{D}_i(P)$ by $t_i$ recovers $D_i(P)$ identically. -/
theorem X_mul_mvLambertTDerivDivX {ℓ : ℕ} (i : Fin ℓ) (P : MvPolynomial (Fin ℓ) ℚ) :
    MvPolynomial.X i * mvLambertTDerivDivX i P = mvLambertTDeriv i P := by
  simp only [mvLambertTDerivDivX_apply, mvLambertTDeriv_apply]; ring

/-- Multivariate tensor product Lambert basis polynomial
$\hat{\xi}_n(t_0, \dots, t_{\ell - 1}) := \prod_{i=0}^{\ell - 1} \hat{\xi}_{n_i}(t_i)$. -/
noncomputable def mvXiHatBasis {ℓ : ℕ} (n : Fin ℓ → ℕ) : MvPolynomial (Fin ℓ) ℚ :=
  ∏ i : Fin ℓ, Polynomial.aeval (MvPolynomial.X i) (xiHat (n i))

private theorem snoc_comp_castSucc {n : ℕ} {α : Type*} (v : Fin (n + 1) → α) :
    Fin.snoc (v ∘ Fin.castSucc) (v (Fin.last n)) = v := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

/-- The multivariate Lambert polynomial family $\{\hat{\xi}_n\}_{n \in \mathbb{N}^\ell}$ is
$\mathbb{Q}$-linearly independent in $\mathbb{Q}[t_0, \dots, t_{\ell - 1}]$. -/
theorem linearIndependent_mvXiHatBasis {ℓ : ℕ} :
    LinearIndependent ℚ (mvXiHatBasis (ℓ := ℓ)) := by
  induction ℓ with
  | zero =>
    rw [linearIndependent_unique_iff]
    intro h0
    have heval := congrArg (MvPolynomial.eval (0 : Fin 0 → ℚ)) h0
    simp [mvXiHatBasis] at heval
  | succ ℓ ih =>
    rw [linearIndependent_iff]
    intro l hl
    by_contra hne
    obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hne
    obtain ⟨vStar, hv_mem, hv_max⟩ :=
      l.support.exists_max_image (fun v ↦ v (Fin.last ℓ)) ⟨v₀, hv₀⟩
    let k := vStar (Fin.last ℓ)
    let Φ : MvPolynomial (Fin (ℓ + 1)) ℚ →ₐ[ℚ] (MvPolynomial (Fin ℓ) ℚ)[X] :=
      MvPolynomial.aeval (Fin.snoc (fun i : Fin ℓ ↦ Polynomial.C (MvPolynomial.X i)) Polynomial.X)
    have hΦ_basis : ∀ v : Fin (ℓ + 1) → ℕ,
        Φ (mvXiHatBasis v) =
          Polynomial.C (mvXiHatBasis (v ∘ Fin.castSucc)) *
            (xiHat (v (Fin.last ℓ))).map (algebraMap ℚ (MvPolynomial (Fin ℓ) ℚ)) := by
      intro v
      rw [mvXiHatBasis, Fin.prod_univ_castSucc, map_mul, map_prod]
      congr 1
      · rw [mvXiHatBasis, map_prod Polynomial.C]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcomp : Φ.comp (Polynomial.aeval (MvPolynomial.X i.castSucc)) =
            (Polynomial.CAlgHom (R := ℚ) (A := MvPolynomial (Fin ℓ) ℚ)).comp
              (Polynomial.aeval (MvPolynomial.X i)) := by
          ext; simp [Φ]
        exact AlgHom.congr_fun hcomp (xiHat (v i.castSucc))
      · have hcomp : Φ.comp (Polynomial.aeval (MvPolynomial.X (Fin.last ℓ))) =
            Polynomial.mapAlgHom (Algebra.ofId ℚ (MvPolynomial (Fin ℓ) ℚ)) := by
          ext; simp [Φ]
        simpa using AlgHom.congr_fun hcomp (xiHat (v (Fin.last ℓ)))
    have hΦ_zero : (Φ (Finsupp.linearCombination ℚ mvXiHatBasis l)).coeff (2 * k + 1) = 0 := by
      rw [hl, map_zero, Polynomial.coeff_zero]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Polynomial.finsetSum_coeff]
      at hΦ_zero
    have hslice : ∑ v ∈ l.support,
        (l v * (xiHat (v (Fin.last ℓ))).coeff (2 * k + 1)) • mvXiHatBasis (v ∘ Fin.castSucc) =
          0 := by
      rw [← hΦ_zero]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [AlgHom.map_smul_of_tower, hΦ_basis, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_C_mul, Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, smul_smul]
    have hfilt : ∑ v ∈ l.support.filter (fun v ↦ v (Fin.last ℓ) = k),
        (l v * ((2 * k - 1)‼ : ℚ)) • mvXiHatBasis (v ∘ Fin.castSucc) = 0 := by
      rw [← hslice, ← Finset.sum_filter_add_sum_filter_not l.support (fun v ↦ v (Fin.last ℓ) = k)]
      have hvanish : ∑ v ∈ l.support.filter (fun v ↦ ¬v (Fin.last ℓ) = k),
          (l v * (xiHat (v (Fin.last ℓ))).coeff (2 * k + 1)) •
            mvXiHatBasis (v ∘ Fin.castSucc) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [Finset.mem_filter] at hv
        have hlt : v (Fin.last ℓ) < k := lt_of_le_of_ne (hv_max v hv.1) hv.2
        rw [(coeff_xiHat_top_and_above (v (Fin.last ℓ))).2 _ (by omega), mul_zero, zero_smul]
      rw [hvanish, add_zero]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv
      rw [hv.2, (coeff_xiHat_top_and_above k).1]
    let S : Finset (Fin ℓ → ℕ) :=
      (l.support.filter (fun v ↦ v (Fin.last ℓ) = k)).image (· ∘ Fin.castSucc)
    let g : (Fin ℓ → ℕ) →₀ ℚ :=
      Finsupp.onFinset S (fun u ↦ l (Fin.snoc u k) * ((2 * k - 1)‼ : ℚ)) (by
        intro u hu
        have hl_ne : l (Fin.snoc u k) ≠ 0 := fun h ↦ hu (by rw [h, zero_mul])
        refine Finset.mem_image.mpr ⟨Fin.snoc u k, Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr hl_ne, by simp⟩, ?_⟩
        ext i; simp)
    have hg_comb : Finsupp.linearCombination ℚ mvXiHatBasis g = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      have hsub : g.support ⊆ S := Finsupp.support_onFinset_subset
      rw [Finset.sum_subset hsub (fun u _ hu ↦ by
        rw [Finsupp.notMem_support_iff.mp hu, zero_smul])]
      have himg : ∑ u ∈ S, g u • mvXiHatBasis u =
          ∑ v ∈ l.support.filter (fun v ↦ v (Fin.last ℓ) = k),
            (l v * ((2 * k - 1)‼ : ℚ)) • mvXiHatBasis (v ∘ Fin.castSucc) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [Finset.mem_filter] at hv
          have hsnoc : Fin.snoc (v ∘ Fin.castSucc) k = v := by
            rw [← hv.2]; exact snoc_comp_castSucc v
          simp [g, hsnoc]
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)
          have hv₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)
          change v₁ ∘ Fin.castSucc = v₂ ∘ Fin.castSucc at heq
          calc
            v₁ = Fin.snoc (v₁ ∘ Fin.castSucc) k := by rw [← hv₁'.2, snoc_comp_castSucc]
            _ = Fin.snoc (v₂ ∘ Fin.castSucc) k := by rw [heq]
            _ = v₂ := by rw [← hv₂'.2, snoc_comp_castSucc]
      exact himg.trans hfilt
    have hg_zero : g = 0 := (linearIndependent_iff.mp ih) g hg_comb
    have hcoeff_vStar : g (vStar ∘ Fin.castSucc) = 0 := by rw [hg_zero]; rfl
    have hsnoc_star : Fin.snoc (vStar ∘ Fin.castSucc) k = vStar := snoc_comp_castSucc vStar
    simp only [g, Finsupp.onFinset_apply, hsnoc_star] at hcoeff_vStar
    have hdf : ((2 * k - 1)‼ : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _))
    exact (Finsupp.mem_support_iff.mp hv_mem) ((mul_eq_zero.mp hcoeff_vStar).resolve_right hdf)

/-- Order-preserving index inclusion $\{0, \dots, \ell - 2\} \hookrightarrow \{0, \dots, \ell - 1\}$
omitting index $j \in \mathrm{Fin}\,\ell$, corresponding to $t_{[\ell; \hat{j}]}$. -/
def deleteIdx {ℓ : ℕ} (j : Fin ℓ) (k : Fin (ℓ - 1)) : Fin ℓ :=
  ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
    have := k.isLt
    have := j.isLt
    split_ifs <;> omega⟩

/-- Monomial divided difference $\Delta_{i, j}(t^m) := \bigl(\prod_{k \neq i} t_k^{m_k}\bigr)
\sum_{s=0}^{m_i - 1} t_i^s t_j^{m_i - 1 - s}$ in $\mathbb{Q}[t_0, \dots, t_{\ell - 1}]$. -/
noncomputable def monomialDividedDiff {ℓ : ℕ} (i j : Fin ℓ) (m : Fin ℓ →₀ ℕ) :
    MvPolynomial (Fin ℓ) ℚ :=
  MvPolynomial.monomial (m.update i 0) (1 : ℚ) *
    ∑ s ∈ Finset.range (m i), MvPolynomial.X i ^ s * MvPolynomial.X j ^ (m i - 1 - s)

/-- Total polynomial divided-difference operator
$\Delta_{i, j} \colon \mathbb{Q}[t_0, \dots, t_{\ell - 1}] \to \mathbb{Q}[t_0, \dots, t_{\ell - 1}]$
sending each monomial $t^m$ to $\bigl(\prod_{k \neq i} t_k^{m_k}\bigr) \sum_{s=0}^{m_i - 1}
t_i^s t_j^{m_i - 1 - s}$. -/
noncomputable def mvDividedDiff {ℓ : ℕ} (i j : Fin ℓ) :
    MvPolynomial (Fin ℓ) ℚ →ₗ[ℚ] MvPolynomial (Fin ℓ) ℚ where
  toFun P := ∑ m ∈ P.support, P.coeff m • monomialDividedDiff i j m
  map_add' P Q := by
    classical
    have hsubP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
    have hsubQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
    have hsubPQ : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hsubPQ (fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      Finset.sum_subset hsubP (fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      Finset.sum_subset hsubQ (fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [add_smul]
  map_smul' r P := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    rw [Finset.sum_subset MvPolynomial.support_smul (fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]

/-- Exact polynomial division identity: multiplying $\Delta_{i, j}(P)$ by $t_i - t_j$ equals
$P - P|_{t_i := t_j}$ for *every* multivariate polynomial $P$. -/
theorem mul_mvDividedDiff_eq_sub_rename {ℓ : ℕ} (i j : Fin ℓ) (P : MvPolynomial (Fin ℓ) ℚ) :
    (MvPolynomial.X i - MvPolynomial.X j) * mvDividedDiff i j P =
      P - MvPolynomial.rename (Function.update id i j) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, hp, hq, map_add]
    ring
  | monomial m r =>
    have hsmul : MvPolynomial.monomial m r = r • MvPolynomial.monomial m (1 : ℚ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul, map_smul, map_smul, Algebra.mul_smul_comm, ← smul_sub]
    congr 1
    have hdd : mvDividedDiff i j (MvPolynomial.monomial m (1 : ℚ)) =
        monomialDividedDiff i j m := by
      simp only [mvDividedDiff, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_subset MvPolynomial.support_monomial_subset (fun u _ hu ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hu, zero_smul])]
      simp [MvPolynomial.coeff_monomial]
    rw [hdd, monomialDividedDiff, mul_left_comm,
      mul_comm (MvPolynomial.X i - MvPolynomial.X j), geom_sum₂_mul]
    have hm_split : MvPolynomial.monomial m (1 : ℚ) =
        MvPolynomial.monomial (m.update i 0) (1 : ℚ) * MvPolynomial.X i ^ m i := by
      have hexp : m = m.update i 0 + Finsupp.single i (m i) := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hexp]
    have hm_ren : MvPolynomial.rename (Function.update id i j) (MvPolynomial.monomial m (1 : ℚ)) =
        MvPolynomial.monomial (m.update i 0) (1 : ℚ) * MvPolynomial.X j ^ m i := by
      rw [hm_split, map_mul, map_pow, MvPolynomial.rename_X, Function.update_self]
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ by
        subst h
        exact (Finsupp.mem_support_iff.mp hk) (by simp)
      simp [hki]
    rw [hm_ren, hm_split, mul_sub]

/-! ### 3. Canonical Published Pillar: Quasi-Polynomiality and Topological Recursion -/

/-- Join-term operator on $\mathbf{H}_{g, \ell - 1}$ in the Mulase–Zhang polynomial topological
recursion: $\sum_{0 \le i < j < \ell} \Delta_{i, j}\bigl(t_i^2(t_j - 1)
D_i(\mathbf{H}_{g, \ell - 1}(t_{[\ell; \hat{j}]})) - t_j^2(t_i - 1)
D_j(\mathbf{H}_{g, \ell - 1}(t_{[\ell; \hat{i}]}))\bigr)$. -/
noncomputable def hurwitzJoinTerm {ℓ : ℕ} (Q : MvPolynomial (Fin (ℓ - 1)) ℚ) :
    MvPolynomial (Fin ℓ) ℚ :=
  ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (i < ·),
    mvDividedDiff i j
      (MvPolynomial.X i ^ 2 * (MvPolynomial.X j - 1) *
          mvLambertTDeriv i (MvPolynomial.rename (deleteIdx j) Q) -
        MvPolynomial.X j ^ 2 * (MvPolynomial.X i - 1) *
          mvLambertTDeriv j (MvPolynomial.rename (deleteIdx i) Q))

/-- Genus-reduction operator $\frac{1}{2} \sum_{i=0}^{\ell - 1} [D_{u_1} D_{u_2}
\mathbf{H}_{g - 1, \ell + 1}(t_{[\ell; \hat{i}]}, u_1, u_2)]_{u_1 = u_2 = t_i}$
(zero at $g = 0$). -/
noncomputable def hurwitzGenusRedTerm (g : ℕ) {ℓ : ℕ} (Q : MvPolynomial (Fin (ℓ + 1)) ℚ) :
    MvPolynomial (Fin ℓ) ℚ :=
  if 1 ≤ g then
    (1 / 2 : ℚ) • ∑ i : Fin ℓ,
      MvPolynomial.rename (Fin.snoc id i)
        (mvLambertTDeriv i.castSucc (mvLambertTDeriv (Fin.last ℓ) Q))
  else 0

/-- Stable-splitting operator $\frac{1}{2} \sum_{i=0}^{\ell - 1}
\sum_{g_1 + g_2 = g, J \sqcup K = [\ell] \setminus \{i\}}^{\mathrm{stable}}
D_i(\mathbf{H}_{g_1, |J| + 1}(t_J, t_i)) \cdot D_i(\mathbf{H}_{g_2, |K| + 1}(t_K, t_i))$. -/
noncomputable def hurwitzStableSplitTerm
    (H : ℕ → ∀ ℓ : ℕ, MvPolynomial (Fin ℓ) ℚ) (g ℓ : ℕ) : MvPolynomial (Fin ℓ) ℚ :=
  (1 / 2 : ℚ) • ∑ i : Fin ℓ, ∑ g₁ ∈ Finset.range (g + 1),
    ∑ J ∈ (Finset.univ.erase i).powerset.filter (fun J : Finset (Fin ℓ) ↦
        2 < 2 * g₁ + (J.card + 1) ∧
          2 < 2 * (g - g₁) + (((Finset.univ.erase i) \ J).card + 1)),
      let K := (Finset.univ.erase i) \ J
      mvLambertTDeriv i
          (MvPolynomial.rename (Fin.snoc (fun k ↦ J.orderEmbOfFin rfl k) i)
            (H g₁ (J.card + 1))) *
        mvLambertTDeriv i
          (MvPolynomial.rename (Fin.snoc (fun k ↦ K.orderEmbOfFin rfl k) i)
            (H (g - g₁) (K.card + 1)))

/-- **Hurwitz Quasi-Polynomiality and Mulase–Zhang Topological Recursion**
(T. Ekedahl, S. Lando, M. Shapiro, and A. Vainshtein, *Hurwitz numbers and intersections on moduli
spaces of curves*, Invent. Math. **146** (2001), 297–327, Theorem 1.1; M. Mulase and N. Zhang,
*Polynomial recursion formula for linear Hodge integrals*, Commun. Number Theory Phys. **4** (2010),
267–293, Theorem 4.2; B. Eynard, M. Mulase, and B. Safnuk, *The Laplace transform of the
cut-and-join equation and the Bouchard–Mariño conjecture on Hurwitz numbers*, Publ. Res. Inst.
Math. Sci. **47** (2011), 629–670, Theorem 3.1 & Theorem 4.1):
for all stable $(g, \ell)$ ($\ell \ge 1$, $2g + \ell > 2$), simple Hurwitz numbers admit a finite
expansion in the basis $\prod_i \mu_i^{\mu_i + n_i} / \mu_i!$ supported in degrees
$2g + \ell \le \sum_i n_i + 3 \le 3g + \ell$, whose Laplace generating polynomials
$\mathbf{H}_{g, \ell} = \sum_n c_{g, \ell}(n) \hat{\xi}_n$ satisfy polynomial topological recursion
for $2g + \ell \ge 4$. -/
megatheorem exists_laplacePoly_and_topologicalRecursion :
    ∃ c : ℕ → ∀ ℓ : ℕ, (Fin ℓ → ℕ) →₀ ℚ,
      (∀ g ℓ : ℕ, 1 ≤ ℓ → 2 < 2 * g + ℓ → ∀ μ : Fin ℓ → ℕ, (∀ i, 0 < μ i) →
        hurwitzNumber g μ =
          ∑ n ∈ (c g ℓ).support,
            c g ℓ n * ∏ i : Fin ℓ, ((μ i : ℚ) ^ (μ i + n i) / ((μ i).factorial : ℚ))) ∧
      (∀ g ℓ : ℕ, 1 ≤ ℓ → 2 < 2 * g + ℓ → ∀ n ∈ (c g ℓ).support,
        2 * g + ℓ ≤ (∑ i : Fin ℓ, n i) + 3 ∧ (∑ i : Fin ℓ, n i) + 3 ≤ 3 * g + ℓ) ∧
      (let H : ℕ → ∀ ℓ : ℕ, MvPolynomial (Fin ℓ) ℚ := fun g ℓ ↦
          ∑ n ∈ (c g ℓ).support, c g ℓ n • mvXiHatBasis n
        ∀ g ℓ : ℕ, 1 ≤ ℓ → 4 ≤ 2 * g + ℓ →
          (2 * (g : ℚ) - 2 + (ℓ : ℚ)) • H g ℓ + ∑ i : Fin ℓ, mvLambertTDerivDivX i (H g ℓ) =
            hurwitzJoinTerm (H g (ℓ - 1)) +
              hurwitzGenusRedTerm g (H (g - 1) (ℓ + 1)) +
              hurwitzStableSplitTerm H g ℓ)

/-- Canonical finitely supported $\hat{\xi}$-expansion coefficients $c_{g, \ell} \colon
\mathbb{N}^\ell \to_0 \mathbb{Q}$ of the stable simple Hurwitz Laplace polynomials. -/
@[megatheorem_corollary]
noncomputable def hurwitzXiCoeff (g ℓ : ℕ) : (Fin ℓ → ℕ) →₀ ℚ :=
  exists_laplacePoly_and_topologicalRecursion.choose g ℓ

/-- Canonical Laplace generating polynomial $\mathbf{H}_{g, \ell}(t_0, \dots, t_{\ell - 1}) :=
\sum_n c_{g, \ell}(n) \hat{\xi}_n(t) \in \mathbb{Q}[t_0, \dots, t_{\ell - 1}]$. -/
@[megatheorem_corollary]
noncomputable def hurwitzLaplacePoly (g ℓ : ℕ) : MvPolynomial (Fin ℓ) ℚ :=
  ∑ n ∈ (hurwitzXiCoeff g ℓ).support, hurwitzXiCoeff g ℓ n • mvXiHatBasis n

/-- Quasi-polynomial expansion of stable simple Hurwitz numbers $H_g(\mu)$ in terms of
`hurwitzXiCoeff g ℓ`. -/
@[megatheorem_corollary]
theorem hurwitzNumber_eq_sum_xiCoeff {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hstab : 2 < 2 * g + ℓ)
    (μ : Fin ℓ → ℕ) (hμ : ∀ i, 0 < μ i) :
    hurwitzNumber g μ =
      ∑ n ∈ (hurwitzXiCoeff g ℓ).support,
        hurwitzXiCoeff g ℓ n * ∏ i : Fin ℓ, ((μ i : ℚ) ^ (μ i + n i) / ((μ i).factorial : ℚ)) :=
  exists_laplacePoly_and_topologicalRecursion.choose_spec.1 g ℓ hℓ hstab μ hμ

/-- Hodge dimension support bounds $2g + \ell \le \sum_i n_i + 3 \le 3g + \ell$ for
`hurwitzXiCoeff g ℓ`. -/
@[megatheorem_corollary]
theorem mem_support_hurwitzXiCoeff_bounds {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hstab : 2 < 2 * g + ℓ)
    {n : Fin ℓ → ℕ} (hn : n ∈ (hurwitzXiCoeff g ℓ).support) :
    2 * g + ℓ ≤ (∑ i : Fin ℓ, n i) + 3 ∧ (∑ i : Fin ℓ, n i) + 3 ≤ 3 * g + ℓ :=
  exists_laplacePoly_and_topologicalRecursion.choose_spec.2.1 g ℓ hℓ hstab n hn

/-- Mulase–Zhang polynomial topological recursion for `hurwitzLaplacePoly g ℓ` whenever
$\ell \ge 1$ and $2g + \ell \ge 4$. -/
@[megatheorem_corollary]
theorem hurwitzLaplacePoly_topologicalRecursion {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hrec : 4 ≤ 2 * g + ℓ) :
    (2 * (g : ℚ) - 2 + (ℓ : ℚ)) • hurwitzLaplacePoly g ℓ +
        ∑ i : Fin ℓ, mvLambertTDerivDivX i (hurwitzLaplacePoly g ℓ) =
      hurwitzJoinTerm (hurwitzLaplacePoly g (ℓ - 1)) +
        hurwitzGenusRedTerm g (hurwitzLaplacePoly (g - 1) (ℓ + 1)) +
        hurwitzStableSplitTerm hurwitzLaplacePoly g ℓ :=
  exists_laplacePoly_and_topologicalRecursion.choose_spec.2.2 g ℓ hℓ hrec

/-- Exact $(0, 3)$ seed polynomial $\mathbf{H}_{0, 3}(t_0, t_1, t_2) = (t_0 - 1)(t_1 - 1)(t_2 - 1)$
deduced from `hurwitzNumber_zero_one_one_one` and `mem_support_hurwitzXiCoeff_bounds`. -/
@[megatheorem_corollary]
theorem hurwitzLaplacePoly_zero_three :
    hurwitzLaplacePoly 0 3 =
      (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) * (MvPolynomial.X 2 - 1) := by
  have hsupp : ∀ n ∈ (hurwitzXiCoeff 0 3).support, n = 0 := by
    intro n hn
    have hb := (mem_support_hurwitzXiCoeff_bounds (by omega) (by omega) hn).2
    have hsum0 : ∑ i : Fin 3, n i = 0 := by omega
    ext i
    exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  have heval := hurwitzNumber_eq_sum_xiCoeff (g := 0) (ℓ := 3) (by omega) (by omega)
    ![1, 1, 1] (by decide)
  rw [hurwitzNumber_zero_one_one_one] at heval
  have hsum_coeff : ∑ n ∈ (hurwitzXiCoeff 0 3).support,
      hurwitzXiCoeff 0 3 n * ∏ i : Fin 3,
        ((![1, 1, 1] i : ℚ) ^ (![1, 1, 1] i + n i) / ((![1, 1, 1] i).factorial : ℚ)) =
      hurwitzXiCoeff 0 3 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [Fin.prod_univ_three]
    · intro n hn hne; exact absurd (hsupp n hn) hne
    · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
  have hc0 : hurwitzXiCoeff 0 3 0 = 1 := hsum_coeff.symm.trans heval.symm
  rw [hurwitzLaplacePoly, Finset.sum_eq_single 0]
  · rw [hc0, one_smul, mvXiHatBasis, Fin.prod_univ_three]
    simp [xiHat_zero]
  · intro n hn hne; exact absurd (hsupp n hn) hne
  · intro hnot; exfalso; have := Finsupp.notMem_support_iff.mp hnot; linarith

/-- Exact $(1, 1)$ seed polynomial $\mathbf{H}_{1, 1}(t_0) = \frac{1}{24}(t_0^3 - t_0^2 - t_0 + 1)$
deduced from `hurwitzNumber_one_one = 0`, `hurwitzNumber_one_two = 1 / 12`, and
`mem_support_hurwitzXiCoeff_bounds`. -/
@[megatheorem_corollary]
theorem hurwitzLaplacePoly_one_one :
    hurwitzLaplacePoly 1 1 =
      (1 / 24 : ℚ) • (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1) := by
  let e0 : Fin 1 → ℕ := fun _ ↦ 0
  let e1 : Fin 1 → ℕ := fun _ ↦ 1
  have he_ne : e0 ≠ e1 := fun h ↦ by simpa [e0, e1] using congrArg (· 0) h
  have hsupp_sub : (hurwitzXiCoeff 1 1).support ⊆ ({e0, e1} : Finset (Fin 1 → ℕ)) := by
    intro n hn
    have hb := (mem_support_hurwitzXiCoeff_bounds (by omega) (by omega) hn).2
    have hn0 : n 0 ≤ 1 := by simpa [Fin.sum_univ_one] using hb
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn0 with h0 | h1
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h1
  have h1 := hurwitzNumber_eq_sum_xiCoeff (g := 1) (ℓ := 1) (by omega) (by omega) ![1] (by decide)
  have h2 := hurwitzNumber_eq_sum_xiCoeff (g := 1) (ℓ := 1) (by omega) (by omega) ![2] (by decide)
  rw [hurwitzNumber_one_one, Finset.sum_subset hsupp_sub (fun n _ hn ↦ by
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]), Finset.sum_pair he_ne] at h1
  rw [hurwitzNumber_one_two, Finset.sum_subset hsupp_sub (fun n _ hn ↦ by
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]), Finset.sum_pair he_ne] at h2
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, e0, e1] at h1 h2
  norm_num at h1 h2
  have hc1 : hurwitzXiCoeff 1 1 e1 = 1 / 24 := by linarith
  have hc0 : hurwitzXiCoeff 1 1 e0 = -((1 / 24 : ℚ)) := by linarith
  rw [hurwitzLaplacePoly, Finset.sum_subset hsupp_sub (fun n _ hn ↦ by
    rw [Finsupp.notMem_support_iff.mp hn, zero_smul]), Finset.sum_pair he_ne, hc0, hc1]
  simp only [mvXiHatBasis, Fin.prod_univ_one, e0, e1, xiHat_zero, xiHat_one, map_sub, map_pow,
    Polynomial.aeval_X, map_one, Algebra.smul_def, map_neg]
  ring

/-- Complexity-threshold sharpness under standard Lean axioms: at $(g, \ell) = (0, 3)$ (where
$2g + \ell = 3 < 4$), the left-hand side operator of topological recursion applied to the seed
polynomial $(t_0 - 1)(t_1 - 1)(t_2 - 1)$ is nonzero. -/
theorem lhs_zero_three_seed_ne_zero :
    let P : MvPolynomial (Fin 3) ℚ :=
      (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) * (MvPolynomial.X 2 - 1)
    (2 * (0 : ℚ) - 2 + (3 : ℚ)) • P + ∑ i : Fin 3, mvLambertTDerivDivX i P ≠ 0 := by
  intro P h
  have heval := congrArg (MvPolynomial.eval (0 : Fin 3 → ℚ)) h
  simp [P, Fin.sum_univ_three] at heval
  norm_num at heval

end PaperLib.SimpleHurwitz
