module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CotangentLie
public import Mathlib.Algebra.CharP.Basic

/-!
# Dieudonné-Cartier Height-1 Rank Theorem

This module proves the Dieudonné-Cartier height-1 rank theorem for finite locally free
commutative group schemes over a field `k` of characteristic `p`: if the augmentation ideal
`I` of the coordinate Hopf algebra `O(K)` satisfies `x ^ p = 0` for all `x ∈ I`, then
`Module.finrank k O(K) = p ^ Module.finrank k (cotangentSpace K)`.

## Main results

- `PaperLib.BarsottiTate.finrank_eq_pow_cotangent_of_height_one`: Dieudonné-Cartier rank formula
  `dim_k O(K) = p ^ dim_k ω_K` for height-1 commutative Hopf algebras in characteristic `p`.

## References

- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in
  Math. 264, Springer, Ch. II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

/-! ## Dieudonné-Cartier Height-1 Rank Theorem -/

section DieudonneCartierHeightOne

private lemma ideal_sup_pow_le {A : Type u} [CommRing A] (I₁ I₂ : Ideal A) :
    ∀ k m n : ℕ, m + n = k → (I₁ ⊔ I₂) ^ k ≤ I₁ ^ m ⊔ I₂ ^ n := by
  intro k
  induction k with
  | zero =>
    intro m n hmn
    have hm : m = 0 := by omega
    subst hm; simp
  | succ k ih =>
    intro m n hmn
    cases m with
    | zero => simp
    | succ m =>
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ, Ideal.mul_sup]
        refine sup_le ?_ ?_
        · have h1 := ih m (n + 1) (by omega)
          refine (Ideal.mul_mono_left h1).trans ?_
          rw [Ideal.sup_mul]
          exact sup_le (by rw [← pow_succ]; exact le_sup_left)
            (Ideal.mul_le_left.trans le_sup_right)
        · have h2 := ih (m + 1) n (by omega)
          refine (Ideal.mul_mono_left h2).trans ?_
          rw [Ideal.sup_mul]
          exact sup_le (Ideal.mul_le_left.trans le_sup_left)
            (by rw [← pow_succ]; exact le_sup_right)

private lemma ideal_nilpotent_of_finset_pow_zero {A : Type u} [CommRing A] {q : ℕ}
    (s : Finset A) (hs : ∀ a ∈ s, a ^ q = 0) :
    ∃ N : ℕ, Ideal.span (s : Set A) ^ N = ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    refine ⟨q + N, ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, eq_bot_iff]
    have hsup : (Ideal.span {a} ⊔ Ideal.span (s : Set A)) ^ (q + N) ≤
        Ideal.span {a} ^ q ⊔ Ideal.span (s : Set A) ^ N :=
      ideal_sup_pow_le _ _ (q + N) q N rfl
    have haq : Ideal.span ({a} : Set A) ^ q = ⊥ := by
      rw [Ideal.span_singleton_pow, hs a (Finset.mem_insert_self a s), Ideal.span_singleton_eq_bot]
    rw [haq, hN, bot_sup_eq] at hsup
    exact hsup

private lemma augmentation_monomials_span_and_filtration {k A : Type u} [Field k] [CommRing A]
    [Bialgebra k A] [Module.Finite k A] {d q : ℕ} (hq : 0 < q)
    (hp : ∀ x ∈ TauCeti.Bialgebra.AugmentationIdeal k A, x ^ q = 0)
    (x : Fin d → A) (hx_mem : ∀ i, x i ∈ TauCeti.Bialgebra.AugmentationIdeal k A)
    (hx_span : Submodule.span k (Set.range (fun i ↦
      (TauCeti.Bialgebra.AugmentationIdeal k A).toCotangent ⟨x i, hx_mem i⟩)) = ⊤) :
    let mon : (Fin d → Fin q) → A := fun e ↦ ∏ i : Fin d, x i ^ (e i : ℕ)
    (Ideal.span (Set.range x) = TauCeti.Bialgebra.AugmentationIdeal k A) ∧
    (Submodule.span k (Set.range mon) = ⊤) ∧
    (∀ m : ℕ, ((TauCeti.Bialgebra.AugmentationIdeal k A ^ m : Ideal A) : Set A) ⊆
      Submodule.span k (mon '' {e : Fin d → Fin q | m ≤ ∑ i : Fin d, (e i : ℕ)})) := by
  classical
  intro mon
  let I := TauCeti.Bialgebra.AugmentationIdeal k A
  have : NeZero q := ⟨hq.ne'⟩
  -- 1. Nilpotency of `I`
  have hI_nil : ∃ N : ℕ, I ^ N = ⊥ := by
    have : FiniteDimensional k I :=
      Submodule.finiteDimensional_of_le (le_top : I.restrictScalars k ≤ ⊤)
    let bI := Module.finBasis k I
    let s : Finset A := Finset.univ.image (fun j ↦ (bI j : A))
    have hIs : I = Ideal.span (s : Set A) := by
      apply le_antisymm
      · intro a ha
        have hrepr := bI.sum_repr ⟨a, ha⟩
        have haeq : a = ∑ j, (bI.repr ⟨a, ha⟩ j) • (bI j : A) := by
          have h1 := (congrArg Subtype.val hrepr).symm
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
        rw [haeq]
        refine Ideal.sum_mem _ fun j _ ↦ ?_
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · rw [Ideal.span_le]
        intro a ha
        rw [Finset.mem_coe, Finset.mem_image] at ha
        obtain ⟨j, _, rfl⟩ := ha
        exact (bI j).2
    rw [hIs]
    refine ideal_nilpotent_of_finset_pow_zero (q := q) s fun a ha ↦ ?_
    rw [Finset.mem_image] at ha
    obtain ⟨j, _, rfl⟩ := ha
    exact hp _ (bI j).2
  obtain ⟨N, hN⟩ := hI_nil
  -- 2. `J = Ideal.span (Set.range x) = I`
  let J : Ideal A := Ideal.span (Set.range x)
  have hJ_le : J ≤ I := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx_mem i)
  have hI_le_J_sq : I ≤ J ⊔ I ^ 2 := by
    intro a ha
    have hmem : I.toCotangent ⟨a, ha⟩ ∈ Submodule.span k (Set.range (fun i ↦
        I.toCotangent ⟨x i, hx_mem i⟩)) := by rw [hx_span]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    let y : A := ∑ i : Fin d, c i • x i
    have hy_mem : y ∈ I := Ideal.sum_mem _ fun i _ ↦ by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hx_mem i)
    have hy_J : y ∈ J := Ideal.sum_mem _ fun i _ ↦ by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hcot : I.toCotangent ⟨y, hy_mem⟩ = I.toCotangent ⟨a, ha⟩ := by
      rw [← hc, Finsupp.sum_fintype c (fun i r ↦ r • I.toCotangent ⟨x i, hx_mem i⟩)
        (fun _ ↦ zero_smul _ _)]
      have h1 : (⟨y, hy_mem⟩ : I) =
          ∑ i : Fin d, algebraMap k A (c i) • (⟨x i, hx_mem i⟩ : I) := by
        ext; simp [y, Algebra.smul_def]
      rw [h1, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, algebraMap_smul]
    have hdiff : y - a ∈ I ^ 2 := (Ideal.toCotangent_eq I).mp hcot
    have haeq : a = y + -(y - a) := by ring
    rw [haeq]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hy_J)
      (Ideal.mem_sup_right (Submodule.neg_mem _ hdiff))
  have hI_le_pow : ∀ n : ℕ, I ≤ J ⊔ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => rw [pow_one]; exact le_sup_right
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      have hmul : I ^ (n + 1) = I ^ n * I := pow_succ I n
      rw [hmul]
      refine (Ideal.mul_mono_right hI_le_J_sq).trans ?_
      rw [Ideal.mul_sup]
      refine sup_le ?_ ?_
      · exact Ideal.mul_le_right.trans le_sup_left
      · rw [← pow_add]; exact le_sup_right
  have hJ_eq : J = I := le_antisymm hJ_le (by
    have h := hI_le_pow N
    rw [pow_succ, hN, Ideal.bot_mul, sup_bot_eq] at h; exact h)
  -- 3. `S_m := span k { mon e | m ≤ deg e }` is closed under multiplication by `x i` into `S_{m+1}`
  let deg : (Fin d → Fin q) → ℕ := fun e ↦ ∑ i : Fin d, (e i : ℕ)
  let S : ℕ → Submodule k A := fun m ↦ Submodule.span k (mon '' {e | m ≤ deg e})
  have hS_mul : ∀ (m : ℕ) (i : Fin d) (z : A), z ∈ S m → x i * z ∈ S (m + 1) := by
    intro m i z hz
    refine Submodule.span_induction (p := fun z _ ↦ x i * z ∈ S (m + 1)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨e, he, rfl⟩
      change m ≤ deg e at he
      by_cases hlt : (e i : ℕ) + 1 < q
      · let e' : Fin d → Fin q := Function.update e i ⟨(e i : ℕ) + 1, hlt⟩
        have hmon : x i * mon e = mon e' := by
          dsimp only [mon]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
          congr 1
          · simp [e']
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hdeg : deg e' = deg e + 1 := by
          dsimp only [deg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h1 : (e' i : ℕ) = (e i : ℕ) + 1 := by simp [e']
          have h2 : ∑ j ∈ Finset.univ.erase i, (e' j : ℕ) =
              ∑ j ∈ Finset.univ.erase i, (e j : ℕ) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          omega
        rw [hmon]
        exact Submodule.subset_span ⟨e', by change m + 1 ≤ deg e'; omega, rfl⟩
      · have heq : (e i : ℕ) + 1 = q := by have := (e i).isLt; omega
        have hzero : x i * mon e = 0 := by
          dsimp only [mon]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ', heq,
            hp (x i) (hx_mem i), zero_mul]
        rw [hzero]; exact Submodule.zero_mem _
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  have hS_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → S m₂ ≤ S m₁ := fun h ↦
    Submodule.span_mono (Set.image_mono fun _ he ↦ h.trans he)
  have hS0_span : S 0 = Submodule.span k (Set.range mon) := by
    simp [S, deg]
  -- 4. `S 0 = ⊤` via `∀ n a, ∃ s ∈ S 0, a - s ∈ I ^ n`
  have hS0_one : (1 : A) ∈ S 0 := by
    have h0 : mon 0 = 1 := by simp [mon]
    rw [← h0]; exact Submodule.subset_span ⟨0, Nat.zero_le _, rfl⟩
  have hS0_prod : ∀ (n : ℕ) (a : A), ∃ s ∈ S 0, a - s ∈ I ^ n := by
    intro n
    induction n with
    | zero => intro a; exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨s₀, hs₀, hrem⟩ := ih a
      suffices hstep : ∀ y ∈ I ^ n, ∃ t ∈ S 0, y - t ∈ I ^ (n + 1) by
        obtain ⟨t, ht, hyt⟩ := hstep (a - s₀) hrem
        refine ⟨s₀ + t, Submodule.add_mem _ hs₀ ht, ?_⟩
        rwa [show a - (s₀ + t) = (a - s₀) - t by ring]
      -- Prove `hstep` by showing every element of `I^n` is mod `I^{n+1}` in `S 0`
      have hIm_step : ∀ m : ℕ, ∀ y ∈ I ^ m, ∃ t ∈ S m, y - t ∈ I ^ (m + 1) := by
        intro m
        induction m with
        | zero =>
          intro y _
          refine ⟨Coalgebra.counit (R := k) y • (1 : A), Submodule.smul_mem _ _ hS0_one, ?_⟩
          rw [pow_one, ← Algebra.algebraMap_eq_smul_one]
          change Coalgebra.counit (R := k) (y - algebraMap k A (Coalgebra.counit (R := k) y)) = 0
          simp
        | succ m ihm =>
          intro y hy
          have hy' : y ∈ I ^ m * J := by rw [hJ_eq, ← pow_succ]; exact hy
          refine Submodule.mul_induction_on hy' ?_ ?_
          · intro u hu v hv
            obtain ⟨tu, htu, hure⟩ := ihm u hu
            rw [Ideal.mem_span_range_iff_exists_fun] at hv
            obtain ⟨c, rfl⟩ := hv
            have hterm : ∀ i : Fin d, ∃ ti ∈ S (m + 1),
                u * (c i * x i) - ti ∈ I ^ (m + 2) := fun i ↦ by
              refine ⟨Coalgebra.counit (R := k) (c i) • (x i * tu),
                Submodule.smul_mem _ _ (hS_mul m i tu htu), ?_⟩
              have hc_mem : c i - algebraMap k A (Coalgebra.counit (R := k) (c i)) ∈ I := by
                change Coalgebra.counit (R := k) _ = 0; simp
              have hsplit : u * (c i * x i) - Coalgebra.counit (R := k) (c i) • (x i * tu) =
                  (u - tu) * (c i * x i) +
                  (c i - algebraMap k A (Coalgebra.counit (R := k) (c i))) * (tu * x i) := by
                rw [Algebra.smul_def]; ring
              rw [hsplit]
              refine Ideal.add_mem _ ?_ ?_
              · rw [pow_succ]
                exact Ideal.mul_mem_mul hure (Ideal.mul_mem_left I _ (hx_mem i))
              · have htu_I : tu ∈ I ^ m := by
                  have := Ideal.sub_mem _ hu (Ideal.pow_le_pow_right (Nat.le_succ m) hure)
                  rwa [sub_sub_cancel] at this
                have h2 : tu * x i ∈ I ^ (m + 1) := by
                  rw [pow_succ]; exact Ideal.mul_mem_mul htu_I (hx_mem i)
                rw [pow_succ']
                exact Ideal.mul_mem_mul hc_mem h2
            choose ti hti_mem hti_rem using hterm
            refine ⟨∑ i, ti i, Submodule.sum_mem _ fun i _ ↦ hti_mem i, ?_⟩
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Ideal.sum_mem _ fun i _ ↦ hti_rem i
          · intro u v hu hv
            obtain ⟨t₁, ht₁, hr₁⟩ := hu
            obtain ⟨t₂, ht₂, hr₂⟩ := hv
            refine ⟨t₁ + t₂, Submodule.add_mem _ ht₁ ht₂, ?_⟩
            rw [show u + v - (t₁ + t₂) = (u - t₁) + (v - t₂) by ring]
            exact Ideal.add_mem _ hr₁ hr₂
      intro y hy
      obtain ⟨t, ht, hyt⟩ := hIm_step n y hy
      exact ⟨t, hS_mono (Nat.zero_le n) ht, hyt⟩
  have hS0_top : S 0 = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨s, hs, hrem⟩ := hS0_prod N a
    rw [hN, Ideal.mem_bot, sub_eq_zero] at hrem
    rwa [hrem]
  -- 5. Filtration `I^m ⊆ S m` by induction on `m`
  have hfilt : ∀ m : ℕ, ((I ^ m : Ideal A) : Set A) ⊆ S m := by
    intro m
    induction m with
    | zero => intro a _; rw [hS0_top]; trivial
    | succ m ih =>
      intro y hy
      have hy' : y ∈ I ^ m * J := by rw [hJ_eq, ← pow_succ]; exact hy
      refine Submodule.mul_induction_on hy' ?_ ?_
      · intro u hu v hv
        rw [Ideal.mem_span_range_iff_exists_fun] at hv
        obtain ⟨c, rfl⟩ := hv
        rw [Finset.mul_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have hcu : c i * u ∈ I ^ m := Ideal.mul_mem_left _ _ hu
        rw [show u * (c i * x i) = x i * (c i * u) by ring]
        exact hS_mul m i (c i * u) (ih hcu)
      · intro u v hu hv; exact Submodule.add_mem _ hu hv
  exact ⟨hJ_eq, hS0_span ▸ hS0_top, hfilt⟩

private noncomputable def leftInvariantDerivation {k A : Type u} [Field k] [CommRing A]
    [Bialgebra k A] (δ : Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)) : A →ₗ[k] A :=
  let δ' : A →ₗ[k] k :=
    (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k).toLinearMap ∘ₗ δ.toLinearMap
  (TensorProduct.rid k A).toLinearMap ∘ₗ (LinearMap.lTensor A δ') ∘ₗ Coalgebra.comul (R := k)

private lemma leftInvariantDerivation_leibniz {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    (δ : Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)) (a b : A) :
    leftInvariantDerivation δ (a * b) =
      a * leftInvariantDerivation δ b + b * leftInvariantDerivation δ a := by
  let δ' : A →ₗ[k] k :=
    (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k).toLinearMap ∘ₗ δ.toLinearMap
  let L : A ⊗[k] A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A δ'
  let E : A ⊗[k] A →ₗ[k] A :=
    (TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A (Coalgebra.counit (R := k))
  have hδ'_mul : ∀ x y : A, δ' (x * y) =
      Coalgebra.counit (R := k) x * δ' y + Coalgebra.counit (R := k) y * δ' x := fun x y ↦ by
    change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k (δ (x * y)) = _
    rw [δ.leibniz, map_add]
    congr 1
    · exact (map_smul (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k)
        (Coalgebra.counit (R := k) x) (δ y)).trans (by rfl)
    · exact (map_smul (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k)
        (Coalgebra.counit (R := k) y) (δ x)).trans (by rfl)
  have hLE : ∀ u v : A ⊗[k] A, L (u * v) = E u * L v + E v * L u := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      rw [add_mul, map_add, map_add, map_add, add_mul, mul_add, hu₁, hu₂]; ring
    | tmul a₁ a₂ =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        rw [mul_add, map_add, map_add, map_add, mul_add, add_mul, hv₁, hv₂]; ring
      | tmul b₁ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, L, E, LinearMap.comp_apply,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, hδ'_mul]
        rw [add_smul, mul_smul, mul_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b₁ a₁]
        simp only [mul_smul]
  have hE : ∀ x : A, E (Coalgebra.comul (R := k) x) = x := fun x ↦ by
    change TensorProduct.rid k A
      ((LinearMap.lTensor A (Coalgebra.counit (R := k)) ∘ₗ Coalgebra.comul (R := k)) x) = x
    rw [Coalgebra.lTensor_counit_comp_comul (R := k) (A := A)]
    change TensorProduct.rid k A (x ⊗ₜ[k] (1 : k)) = x
    rw [TensorProduct.rid_tmul, one_smul]
  change L (Bialgebra.comulAlgHom k A (a * b)) = _
  rw [map_mul, hLE]
  change E (Coalgebra.comul (R := k) a) * L (Coalgebra.comul (R := k) b) +
      E (Coalgebra.comul (R := k) b) * L (Coalgebra.comul (R := k) a) = _
  rw [hE a, hE b]; rfl

private lemma counit_leftInvariantDerivation {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    (δ : Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)) (a : A) :
    Coalgebra.counit (R := k) (leftInvariantDerivation δ a) =
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k (δ a) := by
  let δ' : A →ₗ[k] k :=
    (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k).toLinearMap ∘ₗ δ.toLinearMap
  have hcomp : ∀ t : A ⊗[k] A,
      Coalgebra.counit (R := k) (TensorProduct.rid k A (LinearMap.lTensor A δ' t)) =
        δ' (TensorProduct.lid k A (LinearMap.rTensor A (Coalgebra.counit (R := k)) t)) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, map_add, map_add, hu, hv]
    | tmul a₁ a₂ =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, mul_comm]
  change Coalgebra.counit (R := k)
    (TensorProduct.rid k A (LinearMap.lTensor A δ' (Coalgebra.comul (R := k) a))) = δ' a
  rw [hcomp]
  change δ' (TensorProduct.lid k A
    ((LinearMap.rTensor A (Coalgebra.counit (R := k)) ∘ₗ Coalgebra.comul (R := k)) a)) = δ' a
  rw [Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)]
  change δ' (TensorProduct.lid k A ((1 : k) ⊗ₜ[k] a)) = δ' a
  rw [TensorProduct.lid_tmul, one_smul]

private lemma leftInvariantDerivation_pow {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    (δ : Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)) (a : A) :
    ∀ n : ℕ, leftInvariantDerivation δ (a ^ n) =
      (n : k) • (a ^ (n - 1) * leftInvariantDerivation δ a) := by
  intro n
  induction n with
  | zero =>
    have h1 : leftInvariantDerivation δ (1 : A) = 0 := by
      have h := leftInvariantDerivation_leibniz δ 1 1
      rw [one_mul, one_mul] at h
      exact (add_eq_left.mp h.symm)
    simp [h1]
  | succ n ih =>
    rw [pow_succ', leftInvariantDerivation_leibniz, ih, Nat.succ_sub_one]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, mul_smul_comm, ← mul_assoc, ← pow_succ',
        Nat.cast_succ (m + 1), add_smul, one_smul, add_comm]

private lemma leftInvariantDerivation_prod {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    {ι : Type*} [DecidableEq ι] (δ : Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k))
    (s : Finset ι) (f : ι → A) :
    leftInvariantDerivation δ (∏ j ∈ s, f j) =
      ∑ j ∈ s, (∏ l ∈ s.erase j, f l) * leftInvariantDerivation δ (f j) := by
  induction s using Finset.induction with
  | empty =>
    have h1 : leftInvariantDerivation δ (1 : A) = 0 := by
      simpa using leftInvariantDerivation_pow δ (1 : A) 0
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, leftInvariantDerivation_leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, add_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
      have hae : a ∉ s.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne haj, Finset.prod_insert hae, mul_assoc]

/-- **Dieudonné-Cartier height-1 rank theorem**: over a field `k` of characteristic `p`, if the
augmentation ideal of a finite locally free commutative group scheme `K` is killed by `x ↦ x ^ p`,
then `dim_k O(K) = p ^ dim_k ω_K`. -/
theorem finrank_eq_pow_cotangent_of_height_one {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (K : FiniteGroupScheme k)
    (hp : ∀ x ∈ TauCeti.Bialgebra.AugmentationIdeal k (coordinateHopfAlgebra k K), x ^ p = 0) :
    Module.finrank k (coordinateHopfAlgebra k K) = p ^ Module.finrank k (cotangentSpace K) := by
  classical
  let A := coordinateHopfAlgebra k K
  let I := TauCeti.Bialgebra.AugmentationIdeal k A
  let d := Module.finrank k (cotangentSpace K)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have : FiniteDimensional k (cotangentSpace K) :=
    Module.Finite.of_surjective (TauCeti.Bialgebra.cotangentMap k A)
      (TauCeti.Bialgebra.cotangentMap_surjective k A)
  let b : Module.Basis (Fin d) k (cotangentSpace K) := Module.finBasis k (cotangentSpace K)
  have hlift : ∀ i : Fin d, ∃ a : A, ∃ ha : a ∈ I, I.toCotangent ⟨a, ha⟩ = b i := fun i ↦ by
    obtain ⟨⟨a, ha⟩, hcot⟩ := I.toCotangent_surjective (b i)
    exact ⟨a, ha, hcot⟩
  choose x hx_mem hx_cot using hlift
  let mon : (Fin d → Fin p) → A := fun e ↦ ∏ i : Fin d, x i ^ (e i : ℕ)
  let deg : (Fin d → Fin p) → ℕ := fun e ↦ ∑ i : Fin d, (e i : ℕ)
  have hspan_cot : Submodule.span k (Set.range (fun i ↦ I.toCotangent ⟨x i, hx_mem i⟩)) = ⊤ := by
    simpa only [hx_cot] using b.span_eq
  obtain ⟨_, hspan_mon, hfilt⟩ :=
    augmentation_monomials_span_and_filtration hp_pos hp x hx_mem hspan_cot
  -- Build left-invariant derivations `D i` dual to `x j`
  let δ : Fin d → Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k) :=
    fun i ↦ Derivation.cotangentLinearEquiv (R := k) (A := A) (B := k) (b.coord i)
  let D : Fin d → (A →ₗ[k] A) := fun i ↦ leftInvariantDerivation (δ i)
  have hD_x : ∀ i j : Fin d,
      D i (x j) - algebraMap k A (if j = i then 1 else 0) ∈ I := fun i j ↦ by
    have hco : Coalgebra.counit (R := k) (D i (x j)) = if j = i then 1 else 0 := by
      rw [counit_leftInvariantDerivation,
        Derivation.algEquivSelf_cotangentLinearEquiv_apply,
        TauCeti.Bialgebra.cotangentMap_augmentation k A ⟨x j, hx_mem j⟩, hx_cot j,
        Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    change Coalgebra.counit (R := k) _ = 0
    rw [map_sub, hco, Bialgebra.counit_algebraMap, sub_self]
  have hmon_mem : ∀ e : Fin d → Fin p, mon e ∈ I ^ deg e := fun e ↦ by
    dsimp only [mon, deg]
    have hprod : ∀ s : Finset (Fin d),
        (∏ j ∈ s, x j ^ (e j : ℕ)) ∈ I ^ (∑ j ∈ s, (e j : ℕ)) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx_mem a) _) ih
    exact hprod Finset.univ
  -- Action of `D i` on a monomial `mon e`
  have hD_mon_zero : ∀ (i : Fin d) (e : Fin d → Fin p),
      (e i : ℕ) = 0 → D i (mon e) ∈ I ^ deg e := by
    intro i e hei
    change leftInvariantDerivation (δ i) (∏ j : Fin d, x j ^ (e j : ℕ)) ∈ I ^ deg e
    rw [leftInvariantDerivation_prod]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    rw [leftInvariantDerivation_pow]
    by_cases hje : (e j : ℕ) = 0
    · simp [hje]
    · have hji : j ≠ i := fun h ↦ hje (h ▸ hei)
      have hDx : D i (x j) ∈ I := by
        simpa [hji] using hD_x i j
      have hrest : (∏ l ∈ Finset.univ.erase j, x l ^ (e l : ℕ)) * x j ^ ((e j : ℕ) - 1) ∈
          I ^ (deg e - 1) := by
        have h1 : (∏ l ∈ Finset.univ.erase j, x l ^ (e l : ℕ)) ∈
            I ^ (∑ l ∈ Finset.univ.erase j, (e l : ℕ)) := by
          have hp' : ∀ s : Finset (Fin d),
              (∏ l ∈ s, x l ^ (e l : ℕ)) ∈ I ^ (∑ l ∈ s, (e l : ℕ)) := fun s ↦ by
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx_mem a) _) ih
          exact hp' _
        have hsum : (∑ l ∈ Finset.univ.erase j, (e l : ℕ)) + ((e j : ℕ) - 1) = deg e - 1 := by
          have := Finset.add_sum_erase Finset.univ (fun l ↦ (e l : ℕ)) (Finset.mem_univ j)
          dsimp only [deg]; omega
        rw [← hsum, pow_add]
        exact Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow (hx_mem j) _)
      have hdeg_pos : 1 ≤ deg e := by
        have := Finset.single_le_sum (f := fun l ↦ (e l : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
        dsimp only [deg]; omega
      rw [mul_smul_comm, Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      rw [← mul_assoc, show deg e = (deg e - 1) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_mul hrest hDx
  have hD_mon_pos : ∀ (i : Fin d) (e : Fin d → Fin p) (hei : 0 < (e i : ℕ)),
      let e' : Fin d → Fin p := Function.update e i ⟨(e i : ℕ) - 1, by have := (e i).isLt; omega⟩
      D i (mon e) - ((e i : ℕ) : k) • mon e' ∈ I ^ deg e := by
    intro i e hei e'
    have hmon' : (∏ l ∈ Finset.univ.erase i, x l ^ (e l : ℕ)) * x i ^ ((e i : ℕ) - 1) = mon e' := by
      dsimp only [mon]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
      congr 1
      · simp [e']
      · refine Finset.prod_congr rfl fun l hl ↦ ?_
        simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have hdeg' : deg e' = deg e - 1 := by
      dsimp only [deg]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : (e' i : ℕ) = (e i : ℕ) - 1 := by simp [e']
      have h2 : ∑ l ∈ Finset.univ.erase i, (e' l : ℕ) =
          ∑ l ∈ Finset.univ.erase i, (e l : ℕ) :=
        Finset.sum_congr rfl fun l hl ↦ by
          simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      omega
    have hdeg_pos : 1 ≤ deg e := by
      have := Finset.single_le_sum (f := fun l ↦ (e l : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      dsimp only [deg]; omega
    change leftInvariantDerivation (δ i) (∏ j : Fin d, x j ^ (e j : ℕ)) - _ ∈ I ^ deg e
    rw [leftInvariantDerivation_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      add_sub_right_comm]
    refine Ideal.add_mem _ ?_ ?_
    · rw [leftInvariantDerivation_pow, mul_smul_comm, ← mul_assoc, hmon', ← smul_sub,
        Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      have hr : D i (x i) - 1 ∈ I := by simpa using hD_x i i
      rw [show mon e' * D i (x i) - mon e' = mon e' * (D i (x i) - 1) by ring,
        show deg e = deg e' + 1 by omega, pow_succ]
      exact Ideal.mul_mem_mul (hmon_mem e') hr
    · refine Ideal.sum_mem _ fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [leftInvariantDerivation_pow]
      by_cases hje : (e j : ℕ) = 0
      · simp [hje]
      · have hDx : D i (x j) ∈ I := by simpa [hji] using hD_x i j
        have hrest : (∏ l ∈ Finset.univ.erase j, x l ^ (e l : ℕ)) * x j ^ ((e j : ℕ) - 1) ∈
            I ^ (deg e - 1) := by
          have h1 : (∏ l ∈ Finset.univ.erase j, x l ^ (e l : ℕ)) ∈
              I ^ (∑ l ∈ Finset.univ.erase j, (e l : ℕ)) := by
            have hp' : ∀ s : Finset (Fin d),
                (∏ l ∈ s, x l ^ (e l : ℕ)) ∈ I ^ (∑ l ∈ s, (e l : ℕ)) := fun s ↦ by
              induction s using Finset.induction with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
                exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx_mem a) _) ih
            exact hp' _
          have hsum : (∑ l ∈ Finset.univ.erase j, (e l : ℕ)) + ((e j : ℕ) - 1) = deg e - 1 := by
            have := Finset.add_sum_erase Finset.univ (fun l ↦ (e l : ℕ)) (Finset.mem_univ j)
            dsimp only [deg]; omega
          rw [← hsum, pow_add]
          exact Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow (hx_mem j) _)
        rw [mul_smul_comm, Algebra.smul_def]
        refine Ideal.mul_mem_left _ _ ?_
        rw [← mul_assoc, show deg e = (deg e - 1) + 1 by omega, pow_succ]
        exact Ideal.mul_mem_mul hrest hDx
  -- Linear independence of `mon` by minimal-degree descent
  have hlin : LinearIndependent k mon := by
    rw [Fintype.linearIndependent_iff]
    by_contra hnot
    push Not at hnot
    let P : ℕ → Prop := fun m ↦ ∃ c : (Fin d → Fin p) → k,
      (∃ e, c e ≠ 0 ∧ deg e = m) ∧ (∀ e, c e ≠ 0 → m ≤ deg e) ∧ ∑ e, c e • mon e = 0
    have hP : ∃ m, P m := by
      obtain ⟨c, hsum, e₁, he₁⟩ := hnot
      let s := Finset.univ.filter (fun e ↦ c e ≠ 0)
      have hs : s.Nonempty := ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩
      let m₀ := (s.image deg).min' (hs.image deg)
      have hm₀_mem : m₀ ∈ s.image deg := Finset.min'_mem _ _
      obtain ⟨e₀, he₀s, he₀deg⟩ := Finset.mem_image.mp hm₀_mem
      refine ⟨m₀, c, ⟨e₀, (Finset.mem_filter.mp he₀s).2, he₀deg⟩, fun e he ↦ ?_, hsum⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem deg (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he⟩))
    let m := Nat.find hP
    obtain ⟨c, ⟨e₀, hce₀, hdege₀⟩, hmin, hsum⟩ := Nat.find_spec hP
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have he₀0 : e₀ = 0 := by
        ext j
        have := Finset.single_le_sum (f := fun l ↦ (e₀ l : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
        change (e₀ j : ℕ) = 0; dsimp only [deg] at hdege₀; omega
      have hε : Coalgebra.counit (R := k) (∑ e, c e • mon e) = 0 := by rw [hsum, map_zero]
      rw [map_sum, Finset.sum_eq_single (0 : Fin d → Fin p)] at hε
      · have hmon0 : mon 0 = 1 := by simp [mon]
        rw [map_smul, hmon0, Bialgebra.counit_one, smul_eq_mul, mul_one] at hε
        exact hce₀ (he₀0 ▸ hε)
      · intro e _ he0
        have hne : ∃ j : Fin d, 0 < (e j : ℕ) := by
          by_contra hall; push Not at hall
          exact he0 (funext fun j ↦ Fin.ext (by
            have hj0 := hall j
            change (e j : ℕ) = (0 : Fin p).val
            rw [Fin.val_zero]; omega))
        obtain ⟨j, hj⟩ := hne
        have hmemI : mon e ∈ I := by
          have : 1 ≤ deg e := by
            have := Finset.single_le_sum (f := fun l ↦ (e l : ℕ)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ j)
            dsimp only [deg]; omega
          exact Ideal.pow_le_self (by omega) (hmon_mem e)
        rw [map_smul, show Coalgebra.counit (R := k) (mon e) = 0 from hmemI, smul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    -- Pick `i : Fin d` with `0 < e₀ i`
    have hex_i : ∃ i : Fin d, 0 < (e₀ i : ℕ) := by
      by_contra hall; push Not at hall
      have : deg e₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by have := hall j; omega
      omega
    obtain ⟨i, hi_pos⟩ := hex_i
    -- Apply `D i` to `hsum` and collect degree `m - 1` terms
    let dec : (Fin d → Fin p) → (Fin d → Fin p) := fun e ↦
      Function.update e i ⟨(e i : ℕ) - 1, by have := (e i).isLt; omega⟩
    let mainSum : A := ∑ e ∈ Finset.univ.filter (fun e ↦ deg e = m ∧ 0 < (e i : ℕ)),
      (c e * ((e i : ℕ) : k)) • mon (dec e)
    have hmain_mem : mainSum ∈ I ^ m := by
      have hDsum : ∑ e, c e • D i (mon e) = 0 := by
        calc ∑ e, c e • D i (mon e)
            = ∑ e, D i (c e • mon e) :=
              Finset.sum_congr rfl fun e _ ↦ (map_smul (D i) (c e) (mon e)).symm
          _ = D i (∑ e, c e • mon e) := (map_sum (D i) _ _).symm
          _ = 0 := by rw [hsum, map_zero]
      have hdiff : ∑ e, c e • D i (mon e) - mainSum ∈ I ^ m := by
        rw [show mainSum = ∑ e : Fin d → Fin p,
            if deg e = m ∧ 0 < (e i : ℕ) then (c e * ((e i : ℕ) : k)) • mon (dec e) else 0 by
          simp [mainSum, Finset.sum_filter], ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun e _ ↦ ?_
        by_cases hce : c e = 0
        · simp [hce]
        · have hle : m ≤ deg e := hmin e hce
          by_cases hcond : deg e = m ∧ 0 < (e i : ℕ)
          · simp only [hcond, and_self, ↓reduceIte]
            rw [mul_smul, ← smul_sub, Algebra.smul_def]
            refine Ideal.mul_mem_left _ _ ?_
            rw [← hcond.1]
            exact hD_mon_pos i e hcond.2
          · simp only [hcond, ↓reduceIte, sub_zero]
            rw [Algebra.smul_def]
            refine Ideal.mul_mem_left _ _ ?_
            by_cases hei0 : (e i : ℕ) = 0
            · exact Ideal.pow_le_pow_right hle (hD_mon_zero i e hei0)
            · have hgt : m + 1 ≤ deg e := by
                have : deg e ≠ m := fun h ↦ hcond ⟨h, Nat.pos_of_ne_zero hei0⟩
                omega
              have hrem := hD_mon_pos i e (Nat.pos_of_ne_zero hei0)
              have hdeg_dec : deg (dec e) = deg e - 1 := by
                have hltp : (e i : ℕ) - 1 < p := by have := (e i).isLt; omega
                dsimp only [deg, dec]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                have h1 : (Function.update e i ⟨(e i : ℕ) - 1, hltp⟩ i : ℕ) = (e i : ℕ) - 1 := by
                  simp
                have h2 : ∑ l ∈ Finset.univ.erase i,
                      (Function.update e i ⟨(e i : ℕ) - 1, hltp⟩ l : ℕ) =
                    ∑ l ∈ Finset.univ.erase i, (e l : ℕ) :=
                  Finset.sum_congr rfl fun l hl ↦ by
                    simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
                omega
              have hmon_dec : mon (dec e) ∈ I ^ m :=
                Ideal.pow_le_pow_right (by omega) (hmon_mem (dec e))
              have hrem' : D i (mon e) - ((e i : ℕ) : k) • mon (dec e) ∈ I ^ m :=
                Ideal.pow_le_pow_right hle hrem
              have heqD : D i (mon e) = (D i (mon e) - ((e i : ℕ) : k) • mon (dec e)) +
                  ((e i : ℕ) : k) • mon (dec e) := by ring
              rw [heqD]
              exact Ideal.add_mem _ hrem'
                (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hmon_dec)
      rw [hDsum, zero_sub] at hdiff
      simpa using Submodule.neg_mem _ hdiff
    -- Rewrite `mainSum ∈ I ^ m` in terms of monomials of degree `≥ m`
    have hmain_span : mainSum ∈ Submodule.span k (mon '' {e | m ≤ deg e}) := hfilt m hmain_mem
    rw [Submodule.mem_span_image_iff_exists_fun] at hmain_span
    obtain ⟨s, hs_supp, t, ht_sum⟩ := hmain_span
    let tFun : (Fin d → Fin p) → k := fun e ↦ if h : e ∈ s then t ⟨e, h⟩ else 0
    have ht_zero : ∀ e, deg e < m → tFun e = 0 := fun e hlt ↦ by
      simp only [tFun]
      split_ifs with hmem
      · exfalso
        have : m ≤ deg e := hs_supp (Finset.mem_coe.mpr hmem)
        omega
      · rfl
    have ht_eq : mainSum = ∑ e : Fin d → Fin p, tFun e • mon e := by
      rw [← ht_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · rw [← Finset.sum_attach s (fun e ↦ tFun e • mon e)]
        exact Finset.sum_congr rfl fun e _ ↦ by simp [tFun, e.2]
      · intro e _ he; simp [tFun, he]
    -- Build new relation `c'` of minimal degree `m - 1 < m`
    let cLow : (Fin d → Fin p) → k := fun e' ↦
      if h : deg e' = m - 1 ∧ (e' i : ℕ) + 1 < p then
        let e : Fin d → Fin p := Function.update e' i ⟨(e' i : ℕ) + 1, h.2⟩
        c e * ((e i : ℕ) : k)
      else 0
    have hdeg_upd : ∀ (e : Fin d → Fin p) (v : Fin p),
        deg (Function.update e i v) + (e i : ℕ) = deg e + (v : ℕ) := fun e v ↦ by
      dsimp only [deg]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : (Function.update e i v i : ℕ) = (v : ℕ) := by simp
      have h2 : ∑ l ∈ Finset.univ.erase i, (Function.update e i v l : ℕ) =
          ∑ l ∈ Finset.univ.erase i, (e l : ℕ) :=
        Finset.sum_congr rfl fun l hl ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      omega
    have hmain_eq : mainSum = ∑ e' : Fin d → Fin p, cLow e' • mon e' := by
      have hfilt_sum : ∑ e' : Fin d → Fin p, cLow e' • mon e' =
          ∑ e' ∈ Finset.univ.filter (fun e' ↦ deg e' = m - 1 ∧ (e' i : ℕ) + 1 < p),
            cLow e' • mon e' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e' _ ↦ ?_
        by_cases h : deg e' = m - 1 ∧ (e' i : ℕ) + 1 < p
        · simp [h]
        · simp [cLow, h]
      rw [hfilt_sum]
      dsimp only [mainSum]
      refine Finset.sum_nbij' dec (fun e' ↦
        if h : (e' i : ℕ) + 1 < p then Function.update e' i ⟨(e' i : ℕ) + 1, h⟩ else e')
        ?_ ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hdm, hei⟩ := (Finset.mem_filter.mp he).2
        have hlt : (dec e i : ℕ) + 1 < p := by
          have : (dec e i : ℕ) = (e i : ℕ) - 1 := by simp [dec]
          have := (e i).isLt; omega
        have hd : deg (dec e) = m - 1 := by
          have := hdeg_upd e ⟨(e i : ℕ) - 1, by have := (e i).isLt; omega⟩
          change deg (dec e) + (e i : ℕ) = deg e + ((e i : ℕ) - 1) at this
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hlt⟩
      · intro e' he'
        obtain ⟨hdm', hlt'⟩ := (Finset.mem_filter.mp he').2
        simp only [hlt', ↓reduceDIte]
        have hd : deg (Function.update e' i ⟨(e' i : ℕ) + 1, hlt'⟩) = m := by
          have := hdeg_upd e' ⟨(e' i : ℕ) + 1, hlt'⟩
          change deg (Function.update e' i ⟨(e' i : ℕ) + 1, hlt'⟩) + (e' i : ℕ) =
            deg e' + ((e' i : ℕ) + 1) at this
          omega
        have hpos : 0 < (Function.update e' i ⟨(e' i : ℕ) + 1, hlt'⟩ i : ℕ) := by simp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hpos⟩
      · intro e he
        obtain ⟨_, hei⟩ := (Finset.mem_filter.mp he).2
        have hlt : (dec e i : ℕ) + 1 < p := by
          have : (dec e i : ℕ) = (e i : ℕ) - 1 := by simp [dec]
          have := (e i).isLt; omega
        simp only [hlt, ↓reduceDIte]
        ext j
        by_cases hji : j = i
        · subst hji; simp [dec]; omega
        · simp [dec, Function.update_of_ne hji]
      · intro e' he'
        obtain ⟨_, hlt'⟩ := (Finset.mem_filter.mp he').2
        simp only [hlt', ↓reduceDIte]
        ext j
        by_cases hji : j = i
        · subst hji; simp [dec]
        · simp [dec, Function.update_of_ne hji]
      · intro e he
        obtain ⟨hdm, hei⟩ := (Finset.mem_filter.mp he).2
        have hlt : (dec e i : ℕ) + 1 < p := by
          have : (dec e i : ℕ) = (e i : ℕ) - 1 := by simp [dec]
          have := (e i).isLt; omega
        have hd : deg (dec e) = m - 1 := by
          have := hdeg_upd e ⟨(e i : ℕ) - 1, by have := (e i).isLt; omega⟩
          change deg (dec e) + (e i : ℕ) = deg e + ((e i : ℕ) - 1) at this
          omega
        have hback : Function.update (dec e) i ⟨(dec e i : ℕ) + 1, hlt⟩ = e := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [dec]; omega
          · simp [dec, Function.update_of_ne hji]
        simp only [cLow, hd, hlt, and_self, ↓reduceDIte, hback]
    let c' : (Fin d → Fin p) → k := fun e ↦ cLow e - tFun e
    have hsum' : ∑ e : Fin d → Fin p, c' e • mon e = 0 := by
      simp only [c', sub_smul, Finset.sum_sub_distrib, ← hmain_eq, ← ht_eq, sub_self]
    have hdeg_e0' : deg (dec e₀) = m - 1 := by
      have := hdeg_upd e₀ ⟨(e₀ i : ℕ) - 1, by have := (e₀ i).isLt; omega⟩
      change deg (dec e₀) + (e₀ i : ℕ) = deg e₀ + ((e₀ i : ℕ) - 1) at this
      omega
    have hne_e0' : c' (dec e₀) ≠ 0 := by
      have hlt : (dec e₀ i : ℕ) + 1 < p := by
        have : (dec e₀ i : ℕ) = (e₀ i : ℕ) - 1 := by simp [dec]
        have := (e₀ i).isLt; omega
      have hback : Function.update (dec e₀) i ⟨(dec e₀ i : ℕ) + 1, hlt⟩ = e₀ := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [dec]; omega
        · simp [dec, Function.update_of_ne hji]
      have ht0 : tFun (dec e₀) = 0 := ht_zero (dec e₀) (by omega)
      have hcast : ((e₀ i : ℕ) : k) ≠ 0 := by
        intro h0
        have hdvd : p ∣ (e₀ i : ℕ) := (CharP.cast_eq_zero_iff k p (e₀ i : ℕ)).mp h0
        have hle := Nat.le_of_dvd hi_pos hdvd
        have := (e₀ i).isLt
        omega
      simp only [c', cLow, hdeg_e0', hlt, and_self, ↓reduceDIte, hback, ht0, sub_zero]
      exact mul_ne_zero hce₀ hcast
    have hmin' : ∀ e, c' e ≠ 0 → m - 1 ≤ deg e := by
      intro e hne
      by_contra hlt
      push Not at hlt
      have h1 : cLow e = 0 := by simp [cLow, show deg e ≠ m - 1 by omega]
      have h2 : tFun e = 0 := ht_zero e (by omega)
      exact hne (by simp [c', h1, h2])
    exact Nat.find_min hP (by omega : m - 1 < m) ⟨c', ⟨dec e₀, hne_e0', hdeg_e0'⟩, hmin', hsum'⟩
  -- Conclude `finrank k A = p ^ d` from basis `mon`
  let bA : Module.Basis (Fin d → Fin p) k A := Module.Basis.mk hlin (le_of_eq hspan_mon.symm)
  rw [Module.finrank_eq_card_basis bA, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end DieudonneCartierHeightOne

end PaperLib.BarsottiTate
