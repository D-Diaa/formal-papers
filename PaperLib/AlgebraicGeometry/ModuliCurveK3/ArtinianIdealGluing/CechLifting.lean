module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.RegSeqGluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalGluing

import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.TruncLocalization

/-!
# Affine Čech Vanishing and Artinian Obstruction Lifting

Proves affine Čech `H¹ = 0` for the normal sheaf over a regular-sequence cover and applies it
to construct unobstructed Artinian lifts and global normal-section shifts:

1. **Affine Čech vanishing**: `exists_cech_coboundary_of_regSeq`.
2. **Normal-difference functoriality**: `normalDiff_congr` and `normalDiff_locAwayLiftOfDvd`.
3. **Affine unobstructedness & global shifting**: `exists_affine_lift_succ` and
   `exists_global_shift_of_regSeqCover`.

## Main declarations

* `AlgebraicGeometry.exists_cech_coboundary_of_regSeq`: every Čech 1-cocycle for the normal
  sheaf over a finite affine regular-sequence cover splits as a coboundary.
* `AlgebraicGeometry.normalDiff_congr`, `AlgebraicGeometry.normalDiff_locAwayLiftOfDvd`:
  congruence and localization functoriality of `normalDiff`.
* `AlgebraicGeometry.exists_affine_lift_succ`: affine unobstructedness lifting locally
  regular-sequence ideals from `TruncPoly A n` to `TruncPoly A (n + 1)`.
* `AlgebraicGeometry.exists_global_shift_of_regSeqCover`: global shifting of a locally
  regular-sequence lift by any global normal section `ν : I₀ →ₗ[A] (A ⧸ I₀)`.
-/

@[expose] public section

open scoped BigOperators

namespace AlgebraicGeometry

section CechLifting

private theorem exists_normal_on_gens {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ}
    (h₀ : Fin m → R) (hreg : IsRegSeq h₀) (hspan : Ideal.span (Set.range h₀) = I)
    (v : Fin m → (R ⧸ I)) :
    ∃ φ : I →ₗ[R] (R ⧸ I),
      ∀ j : Fin m, φ ⟨h₀ j, hspan ▸ Ideal.subset_span ⟨j, rfl⟩⟩ = v j := by
  subst hspan
  let e := normalEquivOfKoszul h₀ hreg.hasKoszulSyzygies
  refine ⟨e.symm v, fun j ↦ ?_⟩
  exact congrFun (e.apply_symm_apply v) j

private theorem normal_eq_of_eq_on_gens {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ}
    (h₀ : Fin m → R) (hspan : Ideal.span (Set.range h₀) = I)
    {φ₁ φ₂ : I →ₗ[R] (R ⧸ I)}
    (h : ∀ j : Fin m,
      φ₁ ⟨h₀ j, hspan ▸ Ideal.subset_span ⟨j, rfl⟩⟩ =
        φ₂ ⟨h₀ j, hspan ▸ Ideal.subset_span ⟨j, rfl⟩⟩) :
    φ₁ = φ₂ := by
  ext x
  have hx_span : x.1 ∈ Ideal.span (Set.range h₀) := by rw [hspan]; exact x.2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx_span
  have hx : x = ∑ j : Fin m, c j • (⟨h₀ j, hspan ▸ Ideal.subset_span ⟨j, rfl⟩⟩ : I) :=
    Subtype.ext (by
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul, smul_eq_mul] using hc.symm)
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [LinearMap.map_smul, LinearMap.map_smul, h j]

/-- **Affine Čech `H¹ = 0` for the normal sheaf**: given an affine regular-sequence cover
`s : ι → A` of `Spec(A / I₀)`, every Čech 1-cocycle `ξ u v` on `Away (s u * s v)` splits as
`η u|_{uv} - η v|_{uv}`. -/
theorem exists_cech_coboundary_of_regSeq {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤)
    (m : ι → ℕ) (h₀ : ∀ u : ι, Fin (m u) → Localization.Away (s u))
    (hreg : ∀ u : ι, IsRegSeq (h₀ u))
    (hspan : ∀ u : ι, Ideal.span (Set.range (h₀ u)) =
      Ideal.map (algebraMap A (Localization.Away (s u))) I₀)
    (ξ : ∀ u v : ι,
      Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀
        →ₗ[Localization.Away (s u * s v)]
        (Localization.Away (s u * s v) ⧸
          Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀))
    (hcocycle : ∀ u v w : ι,
      restrictNormalOfDvd I₀ (dvd_mul_right (s u * s v) (s w)) (ξ u v) +
        restrictNormalOfDvd I₀ ⟨s u, by ring⟩ (ξ v w) =
        restrictNormalOfDvd I₀ ⟨s v, by ring⟩ (ξ u w)) :
    ∃ η : ∀ u : ι,
        Ideal.map (algebraMap A (Localization.Away (s u))) I₀
          →ₗ[Localization.Away (s u)]
          (Localization.Away (s u) ⧸
            Ideal.map (algebraMap A (Localization.Away (s u))) I₀),
      ∀ u v : ι,
        restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s v)) (η u) -
          restrictNormalOfDvd I₀ (dvd_mul_left (s v) (s u)) (η v) = ξ u v := by
  classical
  cases nonempty_fintype ι
  -- Step 1: Clear `s w`-denominators of `ξ u w` on generators `h₀ u j` uniformly.
  have hclear : ∀ (u w : ι) (j : Fin (m u)),
      ∃ (k : ℕ)
        (z : Localization.Away (s u) ⧸ Ideal.map (algebraMap A (Localization.Away (s u))) I₀),
        Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away (s u * s w))) I₀)
            (locAwayLiftOfDvd (dvd_mul_right (s u) (s w)))
            (le_comap_locAwayLiftOfDvd I₀ (dvd_mul_right (s u) (s w))) z =
          algebraMap A (Localization.Away (s u * s w)) (s w ^ k) •
            ξ u w ⟨locAwayLiftOfDvd (dvd_mul_right (s u) (s w)) (h₀ u j),
              (map_ideal_locAwayLiftOfDvd (dvd_mul_right (s u) (s w)) I₀) ▸
                Ideal.mem_map_of_mem _ (hspan u ▸ Ideal.subset_span ⟨j, rfl⟩)⟩ :=
    fun u w j ↦ quot_dvd_surj I₀ (s w) rfl _
  choose k₁ z₁ hz₁ using hclear
  let N₁ : ℕ := Finset.univ.sup fun u : ι ↦
    Finset.univ.sup fun w : ι ↦ Finset.univ.sup fun j : Fin (m u) ↦ k₁ u w j
  have hk₁_le : ∀ (u w : ι) (j : Fin (m u)), k₁ u w j ≤ N₁ := fun u w j ↦
    calc k₁ u w j
      _ ≤ Finset.univ.sup (fun j' : Fin (m u) ↦ k₁ u w j') :=
            Finset.le_sup (f := fun j' : Fin (m u) ↦ k₁ u w j') (Finset.mem_univ j)
      _ ≤ Finset.univ.sup (fun w' : ι ↦ Finset.univ.sup fun j' : Fin (m u) ↦ k₁ u w' j') :=
            Finset.le_sup (f := fun w' : ι ↦
              Finset.univ.sup fun j' : Fin (m u) ↦ k₁ u w' j') (Finset.mem_univ w)
      _ ≤ N₁ := Finset.le_sup (f := fun u' : ι ↦
            Finset.univ.sup fun w' : ι ↦
              Finset.univ.sup fun j' : Fin (m u') ↦ k₁ u' w' j') (Finset.mem_univ u)
  let z₁' : ∀ (u w : ι), Fin (m u) →
      Localization.Away (s u) ⧸ Ideal.map (algebraMap A (Localization.Away (s u))) I₀ :=
    fun u w j ↦ algebraMap A (Localization.Away (s u)) (s w ^ (N₁ - k₁ u w j)) • z₁ u w j
  have hqm_smul : ∀ {t₁ t₂ : A} (hdvd : t₁ ∣ t₂) (c : A)
      (z : Localization.Away t₁ ⧸ Ideal.map (algebraMap A (Localization.Away t₁)) I₀),
      Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t₂)) I₀)
          (locAwayLiftOfDvd hdvd) (le_comap_locAwayLiftOfDvd I₀ hdvd)
          (algebraMap A (Localization.Away t₁) c • z) =
        algebraMap A (Localization.Away t₂) c •
          Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t₂)) I₀)
            (locAwayLiftOfDvd hdvd) (le_comap_locAwayLiftOfDvd I₀ hdvd) z := by
    intro t₁ t₂ hdvd c z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      ← map_mul, map_mul, locAwayLiftOfDvd_algebraMap]
  -- Step 2: Assemble `ψ u w` on `Away (s u)` via `normalEquivOfKoszul`.
  have hψ_ex : ∀ u w : ι,
      ∃ ψ : Ideal.map (algebraMap A (Localization.Away (s u))) I₀
          →ₗ[Localization.Away (s u)]
          (Localization.Away (s u) ⧸ Ideal.map (algebraMap A (Localization.Away (s u))) I₀),
        ∀ j : Fin (m u), ψ ⟨h₀ u j, hspan u ▸ Ideal.subset_span ⟨j, rfl⟩⟩ = z₁' u w j :=
    fun u w ↦ exists_normal_on_gens (h₀ u) (hreg u) (hspan u) (z₁' u w)
  choose ψ hψ using hψ_ex
  have hψ_res : ∀ u w : ι,
      restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s w)) (ψ u w) =
        algebraMap A (Localization.Away (s u * s w)) (s w ^ N₁) • ξ u w := fun u w ↦ by
    have hspan_uw :
        Ideal.span (Set.range (locAwayLiftOfDvd (dvd_mul_right (s u) (s w)) ∘ h₀ u)) =
          Ideal.map (algebraMap A (Localization.Away (s u * s w))) I₀ := by
      rw [Set.range_comp, ← Ideal.map_span, hspan u, map_ideal_locAwayLiftOfDvd]
    refine normal_eq_of_eq_on_gens _ hspan_uw fun j ↦ ?_
    change restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s w)) (ψ u w)
        ⟨locAwayLiftOfDvd (dvd_mul_right (s u) (s w)) (h₀ u j), _⟩ = _
    rw [restrictNormalOfDvd_apply I₀ (dvd_mul_right (s u) (s w)) (ψ u w)
        ⟨h₀ u j, hspan u ▸ Ideal.subset_span ⟨j, rfl⟩⟩,
      hψ u w j]
    dsimp only [z₁']
    rw [hqm_smul, hz₁ u w j, smul_smul, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (hk₁_le u w j), LinearMap.smul_apply]
    rfl
  -- Step 3: Check cocycle defect `δ u v w` vanishes after inverting `s w`.
  let δ : ∀ u v w : ι,
      Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀
        →ₗ[Localization.Away (s u * s v)]
        (Localization.Away (s u * s v) ⧸
          Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀) :=
    fun u v w ↦
      restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s v)) (ψ u w) -
        restrictNormalOfDvd I₀ (dvd_mul_left (s v) (s u)) (ψ v w) -
        algebraMap A (Localization.Away (s u * s v)) (s w ^ N₁) • ξ u v
  have hδ_zero : ∀ u v w : ι,
      restrictNormalOfDvd I₀ (dvd_mul_right (s u * s v) (s w)) (δ u v w) = 0 := fun u v w ↦ by
    dsimp only [δ]
    rw [restrictNormalOfDvd_sub, restrictNormalOfDvd_sub,
      restrictNormalOfDvd_comp, restrictNormalOfDvd_comp, restrictNormalOfDvd_smul_algebraMap]
    have h1 : restrictNormalOfDvd I₀
          ((dvd_mul_right (s u) (s v)).trans (dvd_mul_right (s u * s v) (s w))) (ψ u w) =
        restrictNormalOfDvd I₀ ⟨s v, by ring⟩
          (restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s w)) (ψ u w)) :=
      (restrictNormalOfDvd_comp I₀ (dvd_mul_right (s u) (s w)) ⟨s v, by ring⟩ (ψ u w)).symm
    have h2 : restrictNormalOfDvd I₀
          ((dvd_mul_left (s v) (s u)).trans (dvd_mul_right (s u * s v) (s w))) (ψ v w) =
        restrictNormalOfDvd I₀ ⟨s u, by ring⟩
          (restrictNormalOfDvd I₀ (dvd_mul_right (s v) (s w)) (ψ v w)) :=
      (restrictNormalOfDvd_comp I₀ (dvd_mul_right (s v) (s w)) ⟨s u, by ring⟩ (ψ v w)).symm
    rw [h1, h2, hψ_res u w, hψ_res v w,
      restrictNormalOfDvd_smul_algebraMap, restrictNormalOfDvd_smul_algebraMap]
    rw [← smul_sub, ← smul_sub, ← hcocycle u v w, add_sub_cancel_right, sub_self, smul_zero]
  -- Step 4: Clear `s w`-annihilators of `δ u v w` uniformly.
  have hann : ∀ (u v w : ι) (j : Fin (m u)),
      ∃ k : ℕ, algebraMap A (Localization.Away (s u * s v)) (s w ^ k) •
        δ u v w ⟨locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) (h₀ u j),
          (map_ideal_locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) I₀) ▸
            Ideal.mem_map_of_mem _ (hspan u ▸ Ideal.subset_span ⟨j, rfl⟩)⟩ = 0 := by
    intro u v w j
    refine quot_dvd_ker I₀ (s w) rfl _ ?_
    have h := LinearMap.congr_fun (hδ_zero u v w)
      ⟨locAwayLiftOfDvd (dvd_mul_right (s u * s v) (s w))
        (locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) (h₀ u j)),
        (map_ideal_locAwayLiftOfDvd (dvd_mul_right (s u * s v) (s w)) I₀) ▸
          Ideal.mem_map_of_mem _
            ((map_ideal_locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) I₀) ▸
              Ideal.mem_map_of_mem _ (hspan u ▸ Ideal.subset_span ⟨j, rfl⟩))⟩
    rw [restrictNormalOfDvd_apply I₀ (dvd_mul_right (s u * s v) (s w)) (δ u v w)
      ⟨locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) (h₀ u j), _⟩] at h
    exact h
  choose k₂ hk₂ using hann
  let N₂ : ℕ := Finset.univ.sup fun u : ι ↦ Finset.univ.sup fun v : ι ↦
    Finset.univ.sup fun w : ι ↦ Finset.univ.sup fun j : Fin (m u) ↦ k₂ u v w j
  have hk₂_le : ∀ (u v w : ι) (j : Fin (m u)), k₂ u v w j ≤ N₂ := fun u v w j ↦
    calc k₂ u v w j
      _ ≤ Finset.univ.sup (fun j' : Fin (m u) ↦ k₂ u v w j') :=
            Finset.le_sup (f := fun j' : Fin (m u) ↦ k₂ u v w j') (Finset.mem_univ j)
      _ ≤ Finset.univ.sup (fun w' : ι ↦ Finset.univ.sup fun j' : Fin (m u) ↦ k₂ u v w' j') :=
            Finset.le_sup (f := fun w' : ι ↦
              Finset.univ.sup fun j' : Fin (m u) ↦ k₂ u v w' j') (Finset.mem_univ w)
      _ ≤ Finset.univ.sup (fun v' : ι ↦
            Finset.univ.sup fun w' : ι ↦ Finset.univ.sup fun j' : Fin (m u) ↦ k₂ u v' w' j') :=
            Finset.le_sup (f := fun v' : ι ↦
              Finset.univ.sup fun w' : ι ↦
                Finset.univ.sup fun j' : Fin (m u) ↦ k₂ u v' w' j') (Finset.mem_univ v)
      _ ≤ N₂ := Finset.le_sup (f := fun u' : ι ↦
            Finset.univ.sup fun v' : ι ↦
              Finset.univ.sup fun w' : ι ↦
                Finset.univ.sup fun j' : Fin (m u') ↦ k₂ u' v' w' j') (Finset.mem_univ u)
  have hδ_ann : ∀ u v w : ι,
      algebraMap A (Localization.Away (s u * s v)) (s w ^ N₂) • δ u v w = 0 := fun u v w ↦ by
    have hspan_uv :
        Ideal.span (Set.range (locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) ∘ h₀ u)) =
          Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀ := by
      rw [Set.range_comp, ← Ideal.map_span, hspan u, map_ideal_locAwayLiftOfDvd]
    refine normal_eq_of_eq_on_gens _ hspan_uv fun j ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.zero_apply,
      ← Nat.sub_add_cancel (hk₂_le u v w j), pow_add, map_mul, mul_smul]
    change algebraMap A _ _ • (algebraMap A _ (s w ^ k₂ u v w j) •
      δ u v w ⟨locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) (h₀ u j), _⟩) = 0
    rw [hk₂ u v w j, smul_zero]
  -- Step 5: Partition of unity on `s w ^ (N₁ + N₂)` produces the coboundary `η`.
  obtain ⟨e, r, he, hsum⟩ := exists_partition_of_unity I₀ s hcov (fun _ ↦ N₁ + N₂)
  let η : ∀ u : ι,
      Ideal.map (algebraMap A (Localization.Away (s u))) I₀
        →ₗ[Localization.Away (s u)]
        (Localization.Away (s u) ⧸ Ideal.map (algebraMap A (Localization.Away (s u))) I₀) :=
    fun u ↦ ∑ w : ι, algebraMap A (Localization.Away (s u)) (r w * s w ^ N₂) • ψ u w
  refine ⟨η, fun u v ↦ ?_⟩
  have hres_sum : ∀ (t₁ t₂ : A) (hdvd : t₁ ∣ t₂) (f : ι →
      Ideal.map (algebraMap A (Localization.Away t₁)) I₀ →ₗ[Localization.Away t₁]
        (Localization.Away t₁ ⧸ Ideal.map (algebraMap A (Localization.Away t₁)) I₀)),
      restrictNormalOfDvd I₀ hdvd (∑ w : ι, f w) =
        ∑ w : ι, restrictNormalOfDvd I₀ hdvd (f w) := by
    intro t₁ t₂ hdvd f
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · exact normalAway_ext I₀ t₂ fun a ↦ by
        rw [Finset.sum_empty, Finset.sum_empty, restrictNormalOfDvd_algebraMap,
          LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · intro w s_fin hw ih
      rw [Finset.sum_insert hw, Finset.sum_insert hw, restrictNormalOfDvd_add, ih]
  dsimp only [η]
  rw [hres_sum _ _ (dvd_mul_right (s u) (s v)), hres_sum _ _ (dvd_mul_left (s v) (s u)),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ w : ι,
      restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s v))
          (algebraMap A (Localization.Away (s u)) (r w * s w ^ N₂) • ψ u w) -
        restrictNormalOfDvd I₀ (dvd_mul_left (s v) (s u))
          (algebraMap A (Localization.Away (s v)) (r w * s w ^ N₂) • ψ v w) =
        algebraMap A (Localization.Away (s u * s v)) (r w * s w ^ (N₁ + N₂)) • ξ u v := fun w ↦ by
    have hrhs : r w * s w ^ (N₁ + N₂) = r w * (s w ^ N₂ * s w ^ N₁) := by
      rw [add_comm, pow_add]
    rw [hrhs, restrictNormalOfDvd_smul_algebraMap, restrictNormalOfDvd_smul_algebraMap,
      ← smul_sub, map_mul, mul_smul, map_mul, mul_smul, map_mul, mul_smul]
    congr 1
    have h0 := hδ_ann u v w
    dsimp only [δ] at h0
    rw [smul_sub, sub_eq_zero] at h0
    exact h0
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← map_sum]
  have h1e : ∑ w : ι, r w * s w ^ (N₁ + N₂) = 1 - e := by rw [← hsum]; ring
  rw [h1e, map_sub, map_one, sub_smul, one_smul]
  have he_zero : algebraMap A (Localization.Away (s u * s v)) e • ξ u v = 0 := by
    ext x
    rw [LinearMap.smul_apply, LinearMap.zero_apply]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ξ u v x)
    rw [← hb, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem _ he)
  rw [he_zero, sub_zero]

/-- Congruence for `normalDiff` with respect to equal lifted ideals. -/
theorem normalDiff_congr {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I₁ I₂ I₁' I₂' : Ideal (TruncPoly A (n + 1))} (h1 : I₁ = I₁') (h2 : I₂ = I₂')
    (hI₁ : IsKoszulLift I₀ (n + 1) I₁) (hI₂ : IsKoszulLift I₀ (n + 1) I₂)
    (hI₁' : IsKoszulLift I₀ (n + 1) I₁') (hI₂' : IsKoszulLift I₀ (n + 1) I₂')
    (ha : Ideal.map (truncProj A n) I₁ = Ideal.map (truncProj A n) I₂)
    (ha' : Ideal.map (truncProj A n) I₁' = Ideal.map (truncProj A n) I₂') :
    normalDiff hI₁ hI₂ ha = normalDiff hI₁' hI₂' ha' := by
  subst h1 h2; rfl

/-- Compatibility of `normalDiff` with restriction along `locAwayLiftOfDvd` whenever `s ∣ t`. -/
theorem normalDiff_locAwayLiftOfDvd {A : Type*} [CommRing A] (I₀ : Ideal A) {s t : A}
    (hdvd : s ∣ t) {n : ℕ}
    {I I' : Ideal (TruncPoly (Localization.Away s) (n + 1))}
    (hI : IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away s)) I₀) (n + 1) I)
    (hI' : IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away s)) I₀) (n + 1) I')
    (hagree : Ideal.map (truncProj _ n) I = Ideal.map (truncProj _ n) I')
    (hIt : IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away t)) I₀) (n + 1)
      (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1)) I))
    (hI't : IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away t)) I₀) (n + 1)
      (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1)) I'))
    (hagree_t : Ideal.map (truncProj _ n) (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1)) I) =
      Ideal.map (truncProj _ n) (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1)) I')) :
    normalDiff hIt.isKoszulLift hI't.isKoszulLift hagree_t =
      restrictNormalOfDvd I₀ hdvd (normalDiff hI.isKoszulLift hI'.isKoszulLift hagree) := by
  have hmap_id := map_ideal_locAwayLiftOfDvd hdvd I₀
  let f := locAwayLiftOfDvd hdvd
  let hIt' : IsKoszulLift (Ideal.map f (Ideal.map (algebraMap A (Localization.Away s)) I₀)) (n + 1)
      (Ideal.map (truncMap f (n + 1)) I) := hmap_id.symm ▸ hIt.isKoszulLift
  let hI't' : IsKoszulLift (Ideal.map f (Ideal.map (algebraMap A (Localization.Away s)) I₀)) (n + 1)
      (Ideal.map (truncMap f (n + 1)) I') := hmap_id.symm ▸ hI't.isKoszulLift
  apply normalAway_ext I₀ t
  intro a
  rw [restrictNormalOfDvd_algebraMap]
  have hnd := normalDiff_map f hI.isKoszulLift hI'.isKoszulLift hagree hIt' hI't' hagree_t
    ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩
  -- Rewrite the equality `hmap_id` into `hnd`.
  have heq : ∀ (K : Ideal (Localization.Away t)) (hK : Ideal.map f
        (Ideal.map (algebraMap A (Localization.Away s)) I₀) = K)
      (h1 : IsKoszulLift K (n + 1) (Ideal.map (truncMap f (n + 1)) I))
      (h2 : IsKoszulLift K (n + 1) (Ideal.map (truncMap f (n + 1)) I')),
      normalDiff h1 h2 hagree_t ⟨f (algebraMap A (Localization.Away s) a.1),
          hK ▸ Ideal.mem_map_of_mem f (Ideal.mem_map_of_mem _ a.2)⟩ =
        Ideal.quotientMap K f (hK ▸ Ideal.le_comap_map)
          (normalDiff hI.isKoszulLift hI'.isKoszulLift hagree
            ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩) := by
    intro K hK
    subst hK
    intro h1 h2
    exact normalDiff_map f hI.isKoszulLift hI'.isKoszulLift hagree h1 h2 hagree_t
      ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩
  have hres := heq _ hmap_id hIt.isKoszulLift hI't.isKoszulLift
  have harg : (⟨f (algebraMap A (Localization.Away s) a.1),
        hmap_id ▸ Ideal.mem_map_of_mem f (Ideal.mem_map_of_mem _ a.2)⟩ :
        Ideal.map (algebraMap A (Localization.Away t)) I₀) =
      ⟨algebraMap A (Localization.Away t) a.1, Ideal.mem_map_of_mem _ a.2⟩ :=
    Subtype.ext (locAwayLiftOfDvd_algebraMap hdvd a.1)
  rw [harg] at hres
  exact hres

/-- **Affine unobstructedness**: any ideal `I ⊆ TruncPoly A n` that is locally a regular-sequence
lift over a finite affine cover `s` of `Spec(A / I₀)` lifts to `J ⊆ TruncPoly A (n + 1)` with
`Ideal.map (truncProj A n) J = I`. -/
theorem exists_affine_lift_succ {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤)
    (m : ι → ℕ) (h₀ : ∀ u : ι, Fin (m u) → Localization.Away (s u))
    (hreg0 : ∀ u : ι, IsRegSeq (h₀ u))
    (hspan0 : ∀ u : ι, Ideal.span (Set.range (h₀ u)) =
      Ideal.map (algebraMap A (Localization.Away (s u))) I₀)
    {n : ℕ} (I : Ideal (TruncPoly A n))
    (hbase : Ideal.map (truncToBase A n) I = I₀)
    (hI : ∀ u : ι,
      IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u))) I₀) n
        (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I)) :
    ∃ J : Ideal (TruncPoly A (n + 1)),
      Ideal.map (truncProj A n) J = I ∧
      Ideal.map (truncToBase A (n + 1)) J = I₀ ∧
      ∀ u : ι,
        IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u))) I₀) (n + 1)
          (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) J) := by
  -- Step 1: Lift locally on each `Away (s u)`.
  choose Jraw hJraw hJraw_proj using fun u : ι ↦ exists_regSeqLift_succ (hI u)
  -- Step 2: Form the Čech 1-cocycle `ξ u v := normalDiff (Jraw u|_{uv}) (Jraw v|_{uv})`.
  have hproj_lift : ∀ {t₁ t₂ : A} (hdvd : t₁ ∣ t₂)
      (K : Ideal (TruncPoly (Localization.Away t₁) (n + 1))),
      Ideal.map (truncProj (Localization.Away t₂) n)
          (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1)) K) =
        Ideal.map (truncMap (locAwayLiftOfDvd hdvd) n)
          (Ideal.map (truncProj (Localization.Away t₁) n) K) := by
    intro t₁ t₂ hdvd K
    rw [Ideal.map_map, Ideal.map_map]
    congr 1; exact RingHom.ext fun x ↦ truncProj_truncMap _ n x
  have hmap_I : ∀ {t₁ t₂ : A} (hdvd : t₁ ∣ t₂),
      Ideal.map (truncMap (locAwayLiftOfDvd hdvd) n)
          (Ideal.map (truncMap (algebraMap A (Localization.Away t₁)) n) I) =
        Ideal.map (truncMap (algebraMap A (Localization.Away t₂)) n) I := by
    intro t₁ t₂ hdvd
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, ← truncMap_comp]
      have h : (locAwayLiftOfDvd hdvd).comp (algebraMap A (Localization.Away t₁)) =
          algebraMap A (Localization.Away t₂) :=
        RingHom.ext fun a ↦ locAwayLiftOfDvd_algebraMap hdvd a
      rw [h]
  have hL_reg : ∀ u v : ι,
      IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀) (n + 1)
        (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1)) (Jraw u)) :=
    fun u v ↦ (map_ideal_locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) I₀) ▸
      (hJraw u).of_locAwayLiftOfDvd (dvd_mul_right (s u) (s v))
  have hR_reg : ∀ u v : ι,
      IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀) (n + 1)
        (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1)) (Jraw v)) :=
    fun u v ↦ (map_ideal_locAwayLiftOfDvd (dvd_mul_left (s v) (s u)) I₀) ▸
      (hJraw v).of_locAwayLiftOfDvd (dvd_mul_left (s v) (s u))
  have hagree_uv : ∀ u v : ι,
      Ideal.map (truncProj (Localization.Away (s u * s v)) n)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1)) (Jraw u)) =
        Ideal.map (truncProj (Localization.Away (s u * s v)) n)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1))
            (Jraw v)) := fun u v ↦ by
    rw [hproj_lift, hproj_lift, hJraw_proj u, hJraw_proj v, hmap_I, hmap_I]
  let ξ : ∀ u v : ι,
      Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀
        →ₗ[Localization.Away (s u * s v)]
        (Localization.Away (s u * s v) ⧸
          Ideal.map (algebraMap A (Localization.Away (s u * s v))) I₀) :=
    fun u v ↦ normalDiff (hL_reg u v).isKoszulLift (hR_reg u v).isKoszulLift (hagree_uv u v)
  have hcocycle : ∀ u v w : ι,
      restrictNormalOfDvd I₀ (dvd_mul_right (s u * s v) (s w)) (ξ u v) +
        restrictNormalOfDvd I₀ ⟨s u, by ring⟩ (ξ v w) =
        restrictNormalOfDvd I₀ ⟨s v, by ring⟩ (ξ u w) := fun u v w ↦ by
    have hcomp_map : ∀ {a b : A} (h1 : a ∣ b) (h2 : b ∣ s u * s v * s w)
        (K : Ideal (TruncPoly (Localization.Away a) (n + 1))),
        Ideal.map (truncMap (locAwayLiftOfDvd h2) (n + 1))
            (Ideal.map (truncMap (locAwayLiftOfDvd h1) (n + 1)) K) =
          Ideal.map (truncMap (locAwayLiftOfDvd (h1.trans h2)) (n + 1)) K := by
      intro a b h1 h2 K
      rw [Ideal.map_map]
      congr 1
      exact RingHom.ext fun x ↦ by
        rw [RingHom.comp_apply, ← truncMap_comp, locAwayLiftOfDvd_comp]
    let d_u : s u ∣ s u * s v * s w := (dvd_mul_right (s u) (s v)).trans (dvd_mul_right _ _)
    let d_v : s v ∣ s u * s v * s w := (dvd_mul_left (s v) (s u)).trans (dvd_mul_right _ _)
    let d_w : s w ∣ s u * s v * s w := dvd_mul_left (s w) (s u * s v)
    let K_u := Ideal.map (truncMap (locAwayLiftOfDvd d_u) (n + 1)) (Jraw u)
    let K_v := Ideal.map (truncMap (locAwayLiftOfDvd d_v) (n + 1)) (Jraw v)
    let K_w := Ideal.map (truncMap (locAwayLiftOfDvd d_w) (n + 1)) (Jraw w)
    have hKu : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1) K_u :=
      (map_ideal_locAwayLiftOfDvd d_u I₀) ▸ (hJraw u).of_locAwayLiftOfDvd d_u
    have hKv : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1) K_v :=
      (map_ideal_locAwayLiftOfDvd d_v I₀) ▸ (hJraw v).of_locAwayLiftOfDvd d_v
    have hKw : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1) K_w :=
      (map_ideal_locAwayLiftOfDvd d_w I₀) ▸ (hJraw w).of_locAwayLiftOfDvd d_w
    have h_uv : Ideal.map (truncProj _ n) K_u = Ideal.map (truncProj _ n) K_v := by
      rw [hproj_lift, hproj_lift, hJraw_proj u, hJraw_proj v, hmap_I, hmap_I]
    have h_vw : Ideal.map (truncProj _ n) K_v = Ideal.map (truncProj _ n) K_w := by
      rw [hproj_lift, hproj_lift, hJraw_proj v, hJraw_proj w, hmap_I, hmap_I]
    have h1 : restrictNormalOfDvd I₀ (dvd_mul_right (s u * s v) (s w)) (ξ u v) =
        normalDiff hKu.isKoszulLift hKv.isKoszulLift h_uv := by
      have hd1 : s u * s v ∣ s u * s v * s w := dvd_mul_right (s u * s v) (s w)
      have := (normalDiff_locAwayLiftOfDvd I₀ hd1
        (hL_reg u v) (hR_reg u v) (hagree_uv u v)
        (by rw [hcomp_map]; exact hKu) (by rw [hcomp_map]; exact hKv)
        (by rw [hcomp_map, hcomp_map]; exact h_uv)).symm
      rw [this]
      exact normalDiff_congr (hcomp_map _ hd1 (Jraw u)) (hcomp_map _ hd1 (Jraw v)) _ _ _ _ _ _
    have h2 : restrictNormalOfDvd I₀ ⟨s u, by ring⟩ (ξ v w) =
        normalDiff hKv.isKoszulLift hKw.isKoszulLift h_vw := by
      have hd2 : s v * s w ∣ s u * s v * s w := ⟨s u, by ring⟩
      have := (normalDiff_locAwayLiftOfDvd I₀ hd2
        (hL_reg v w) (hR_reg v w) (hagree_uv v w)
        (by rw [hcomp_map]; exact hKv) (by rw [hcomp_map]; exact hKw)
        (by rw [hcomp_map, hcomp_map]; exact h_vw)).symm
      rw [this]
      exact normalDiff_congr (hcomp_map _ hd2 (Jraw v)) (hcomp_map _ hd2 (Jraw w)) _ _ _ _ _ _
    have h3 : restrictNormalOfDvd I₀ ⟨s v, by ring⟩ (ξ u w) =
        normalDiff hKu.isKoszulLift hKw.isKoszulLift (h_uv.trans h_vw) := by
      have hd3 : s u * s w ∣ s u * s v * s w := ⟨s v, by ring⟩
      have := (normalDiff_locAwayLiftOfDvd I₀ hd3
        (hL_reg u w) (hR_reg u w) (hagree_uv u w)
        (by rw [hcomp_map]; exact hKu) (by rw [hcomp_map]; exact hKw)
        (by rw [hcomp_map, hcomp_map]; exact h_uv.trans h_vw)).symm
      rw [this]
      exact normalDiff_congr (hcomp_map _ hd3 (Jraw u)) (hcomp_map _ hd3 (Jraw w)) _ _ _ _ _ _
    rw [h1, h2, h3]
    exact normalDiff_add hKu.isKoszulLift hKv.isKoszulLift hKw.isKoszulLift h_uv h_vw
  -- Step 3: Split `ξ` via affine Čech `H¹ = 0` and shift each `Jraw u` by `η u`.
  obtain ⟨η, hη⟩ := exists_cech_coboundary_of_regSeq I₀ s hcov m h₀ hreg0 hspan0 ξ hcocycle
  choose Jloc hJloc hJloc_agree hJloc_nd using
    fun u : ι ↦ exists_shift_regSeqLift (hJraw u) (η u)
  -- Step 4: Verify pairwise overlap equality and glue.
  have hoverlap : ∀ u v : ι,
      Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1)) (Jloc u) =
        Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1)) (Jloc v) :=
    fun u v ↦ by
      have hLu : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1)) (Jloc u)) :=
        (map_ideal_locAwayLiftOfDvd _ I₀) ▸ (hJloc u).of_locAwayLiftOfDvd _
      have hRv : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1)) (Jloc v)) :=
        (map_ideal_locAwayLiftOfDvd _ I₀) ▸ (hJloc v).of_locAwayLiftOfDvd _
      have ha1 : Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1))
              (Jraw u)) =
          Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1))
              (Jloc u)) := by
        rw [hproj_lift, hproj_lift, hJloc_agree u]
      have ha2 : Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1)) (Jraw v)) =
          Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1))
              (Jloc v)) := by
        rw [hproj_lift, hproj_lift, hJloc_agree v]
      have ha_loc : Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1))
              (Jloc u)) =
          Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1))
              (Jloc v)) :=
        ha1.symm.trans ((hagree_uv u v).trans ha2)
      refine eq_of_normalDiff_eq_zero hLu.isKoszulLift hRv.isKoszulLift ha_loc ?_
      have hnd1 := normalDiff_locAwayLiftOfDvd I₀ (dvd_mul_right (s u) (s v))
        (hJraw u) (hJloc u) (hJloc_agree u) (hL_reg u v) hLu ha1
      have hnd2 := normalDiff_locAwayLiftOfDvd I₀ (dvd_mul_left (s v) (s u))
        (hJraw v) (hJloc v) (hJloc_agree v) (hR_reg u v) hRv ha2
      rw [hJloc_nd u] at hnd1
      rw [hJloc_nd v] at hnd2
      have hsum1 := normalDiff_add (hL_reg u v).isKoszulLift hLu.isKoszulLift hRv.isKoszulLift
        ha1 ha_loc
      have hsum2 := normalDiff_add (hL_reg u v).isKoszulLift (hR_reg u v).isKoszulLift
        hRv.isKoszulLift (hagree_uv u v) ha2
      have heq := hsum1.trans hsum2.symm
      rw [hnd1, hnd2] at heq
      have hη_eq : restrictNormalOfDvd I₀ (dvd_mul_right (s u) (s v)) (η u) =
          ξ u v + restrictNormalOfDvd I₀ (dvd_mul_left (s v) (s u)) (η v) := by
        rw [← hη u v, sub_add_cancel]
      exact add_left_cancel (heq.trans (by rw [← hη_eq, add_zero]))
  obtain ⟨hJ_loc, hJ_base⟩ := gluedIdeal_spec I₀ s hcov (n + 1) Jloc
    (fun u ↦ (hJloc u).map_truncToBase) hoverlap
  let J : Ideal (TruncPoly A (n + 1)) :=
    ⨅ u : ι, Ideal.comap (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) (Jloc u)
  have hJ_proj : Ideal.map (truncProj A n) J = I := by
    refine eq_of_map_truncMap_away_eq I₀ s hcov n (Ideal.map (truncProj A n) J) I ?_ hbase.ge ?_
    · rw [Ideal.map_map]
      have hcomm : (truncToBase A n).comp (truncProj A n) = truncToBase A (n + 1) :=
        RingHom.ext (truncToBase_comp_truncProj A n)
      rw [hcomm, hJ_base]
    · intro u
      rw [Ideal.map_map]
      have hcomm : (truncMap (algebraMap A (Localization.Away (s u))) n).comp (truncProj A n) =
          (truncProj _ n).comp (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) :=
        RingHom.ext fun x ↦ (truncProj_truncMap _ n x).symm
      rw [hcomm, ← Ideal.map_map, hJ_loc u, ← hJloc_agree u, hJraw_proj u]
  exact ⟨J, hJ_proj, hJ_base, fun u ↦ hJ_loc u ▸ hJloc u⟩

/-- **Global affine shifting**: given a regular-sequence lift `I ⊆ TruncPoly A (n + 1)` over a
finite affine cover `s` of `Spec(A / I₀)` and any global normal section `ν : I₀ →ₗ[A] (A ⧸ I₀)`,
there exists a shifted lift `I'` with the same reduction mod `ε^(n+1)` whose local `normalDiff`
on every open `Away (s u)` equals `restrictNormalAway I₀ (s u) ν`. -/
theorem exists_global_shift_of_regSeqCover {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤) {n : ℕ}
    (I : Ideal (TruncPoly A (n + 1)))
    (hbase : Ideal.map (truncToBase A (n + 1)) I = I₀)
    (hI : ∀ u : ι,
      IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u))) I₀) (n + 1)
        (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) I))
    (ν : I₀ →ₗ[A] (A ⧸ I₀)) :
    ∃ (I' : Ideal (TruncPoly A (n + 1)))
      (_hproj : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I')
      (hI' : ∀ u : ι,
        IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u))) I₀) (n + 1)
          (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) I')),
      Ideal.map (truncToBase A (n + 1)) I' = I₀ ∧
      ∀ (u : ι) (ha : Ideal.map (truncProj (Localization.Away (s u)) n)
          (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) I) =
        Ideal.map (truncProj (Localization.Away (s u)) n)
          (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) I')),
        normalDiff (hI u).isKoszulLift (hI' u).isKoszulLift ha =
          restrictNormalAway I₀ (s u) ν := by
  choose Jloc hJloc hJloc_agree hJloc_nd using
    fun u : ι ↦ exists_shift_regSeqLift (hI u) (restrictNormalAway I₀ (s u) ν)
  have hproj_lift : ∀ {t₁ t₂ : A} (hdvd : t₁ ∣ t₂)
      (K : Ideal (TruncPoly (Localization.Away t₁) (n + 1))),
      Ideal.map (truncProj (Localization.Away t₂) n)
          (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1)) K) =
        Ideal.map (truncMap (locAwayLiftOfDvd hdvd) n)
          (Ideal.map (truncProj (Localization.Away t₁) n) K) := by
    intro t₁ t₂ hdvd K
    rw [Ideal.map_map, Ideal.map_map]
    congr 1; exact RingHom.ext fun x ↦ truncProj_truncMap _ n x
  have hmap_I : ∀ {t₁ t₂ : A} (hdvd : t₁ ∣ t₂),
      Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1))
          (Ideal.map (truncMap (algebraMap A (Localization.Away t₁)) (n + 1)) I) =
        Ideal.map (truncMap (algebraMap A (Localization.Away t₂)) (n + 1)) I := by
    intro t₁ t₂ hdvd
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, ← truncMap_comp]
      have h : (locAwayLiftOfDvd hdvd).comp (algebraMap A (Localization.Away t₁)) =
          algebraMap A (Localization.Away t₂) :=
        RingHom.ext fun a ↦ locAwayLiftOfDvd_algebraMap hdvd a
      rw [h]
  have hoverlap : ∀ u v : ι,
      Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1)) (Jloc u) =
        Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1)) (Jloc v) :=
    fun u v ↦ by
      let Iuv := Ideal.map (truncMap (algebraMap A (Localization.Away (s u * s v))) (n + 1)) I
      have hIuv : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1) Iuv := by
        dsimp only [Iuv]
        rw [← hmap_I (dvd_mul_right (s u) (s v))]
        exact (map_ideal_locAwayLiftOfDvd _ I₀) ▸ (hI u).of_locAwayLiftOfDvd _
      have hLu : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1)) (Jloc u)) :=
        (map_ideal_locAwayLiftOfDvd _ I₀) ▸ (hJloc u).of_locAwayLiftOfDvd _
      have hRv : IsRegSeqLift (Ideal.map (algebraMap A _) I₀) (n + 1)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1)) (Jloc v)) :=
        (map_ideal_locAwayLiftOfDvd _ I₀) ▸ (hJloc v).of_locAwayLiftOfDvd _
      have ha1 : Ideal.map (truncProj _ n) Iuv = Ideal.map (truncProj _ n)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1))
            (Jloc u)) := by
        dsimp only [Iuv]
        rw [← hmap_I (dvd_mul_right (s u) (s v)), hproj_lift, hproj_lift, hJloc_agree u]
      have ha2 : Ideal.map (truncProj _ n) Iuv = Ideal.map (truncProj _ n)
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1))
            (Jloc v)) := by
        dsimp only [Iuv]
        rw [← hmap_I (dvd_mul_left (s v) (s u)), hproj_lift, hproj_lift, hJloc_agree v]
      have ha_loc : Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) (n + 1))
              (Jloc u)) =
          Ideal.map (truncProj _ n)
            (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) (n + 1))
              (Jloc v)) := ha1.symm.trans ha2
      refine eq_of_normalDiff_eq_zero hLu.isKoszulLift hRv.isKoszulLift ha_loc ?_
      have hnd1 : normalDiff hIuv.isKoszulLift hLu.isKoszulLift ha1 =
          restrictNormalAway I₀ (s u * s v) ν := by
        have htmp := normalDiff_locAwayLiftOfDvd I₀ (dvd_mul_right (s u) (s v))
          (hI u) (hJloc u) (hJloc_agree u)
          (by rw [hmap_I]; exact hIuv) hLu (by rw [hmap_I]; exact ha1)
        rw [hJloc_nd u, restrictNormalOfDvd_restrictNormalAway] at htmp
        exact (normalDiff_congr (hmap_I (dvd_mul_right (s u) (s v))).symm rfl
          _ _ _ _ _ _).trans htmp
      have hnd2 : normalDiff hIuv.isKoszulLift hRv.isKoszulLift ha2 =
          restrictNormalAway I₀ (s u * s v) ν := by
        have htmp := normalDiff_locAwayLiftOfDvd I₀ (dvd_mul_left (s v) (s u))
          (hI v) (hJloc v) (hJloc_agree v)
          (by rw [hmap_I]; exact hIuv) hRv (by rw [hmap_I]; exact ha2)
        rw [hJloc_nd v, restrictNormalOfDvd_restrictNormalAway] at htmp
        exact (normalDiff_congr (hmap_I (dvd_mul_left (s v) (s u))).symm rfl
          _ _ _ _ _ _).trans htmp
      have hsum := normalDiff_add hIuv.isKoszulLift hLu.isKoszulLift hRv.isKoszulLift ha1 ha_loc
      rw [hnd1, hnd2] at hsum
      exact add_left_cancel (hsum.trans (add_zero _).symm)
  obtain ⟨hI'_loc, hI'_base⟩ := gluedIdeal_spec I₀ s hcov (n + 1) Jloc
    (fun u ↦ (hJloc u).map_truncToBase) hoverlap
  let I' : Ideal (TruncPoly A (n + 1)) :=
    ⨅ u : ι, Ideal.comap (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) (Jloc u)
  have hproj : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I' := by
    refine eq_of_map_truncMap_away_eq I₀ s hcov n _ _ ?_ ?_ fun u ↦ ?_
    · rw [Ideal.map_map]
      have hcomm : (truncToBase A n).comp (truncProj A n) = truncToBase A (n + 1) :=
        RingHom.ext (truncToBase_comp_truncProj A n)
      rw [hcomm, hbase]
    · rw [Ideal.map_map]
      have hcomm : (truncToBase A n).comp (truncProj A n) = truncToBase A (n + 1) :=
        RingHom.ext (truncToBase_comp_truncProj A n)
      rw [hcomm, hI'_base]
    · rw [Ideal.map_map, Ideal.map_map]
      have hcomm : (truncMap (algebraMap A (Localization.Away (s u))) n).comp (truncProj A n) =
          (truncProj _ n).comp (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) :=
        RingHom.ext fun x ↦ (truncProj_truncMap _ n x).symm
      rw [hcomm, ← Ideal.map_map, ← Ideal.map_map, hI'_loc u, hJloc_agree u]
  refine ⟨I', hproj, fun u ↦ hI'_loc u ▸ hJloc u, hI'_base, fun u ha ↦ ?_⟩
  exact (normalDiff_congr rfl (hI'_loc u) _ _ (hI u).isKoszulLift (hJloc u).isKoszulLift
    ha (hJloc_agree u)).trans (hJloc_nd u)

end CechLifting

end AlgebraicGeometry
