module

public import PaperLib.AlgebraicGeometry.Cohomology.BicomplexHomology
public import PaperLib.AlgebraicGeometry.Cohomology.DeligneCup

/-!
# Algebraic Deligne–Illusie Bicomplex and Frobenius Descent

This module assembles the local antisymmetrized Deligne–Illusie splittings from `DeligneCup` into a
column-filtered bicomplex morphism `Tot(K C) ⟶ Tot(L C)` for any simplicial cover of smooth
`W₂(κ)`-lifts `C : W2Cover κ p d m` with `d < p`, yielding Frobenius descent on row cohomology.

## Main declarations

* `W2Cover`: simplicial data of a finite affine `W₂(κ)`-lifted open cover equipped with compatible
  local Frobenius lifts and a multiplicative `1`-cocycle of invertible transition units.
* `simplexFace`, `simplexBack`, `range_simplexFace_subset`, `range_simplexBack_subset`: face and
  back-face simplex maps with range inclusion lemmas.
* `dhK`, `dhK_comp_dh`, `K`, `K_dv`: Frobenius-twisted Čech–forms bicomplex `K C` with horizontal
  Čech differential twisted by the cocycle and zero vertical differential.
* `dhL`, `dvL`, `dhL_comp_dh`, `dvL_comp_dv`, `dhL_comp_dv`, `L`: Čech–de Rham bicomplex `L C` with
  horizontal Čech differential twisted by the `p`-th power of the cocycle and vertical de Rham
  differential.
* `subsingleton_homology_K_row_of_L_rows`: algebraic Deligne–Illusie Frobenius descent theorem;
  vanishing of `H^a((L C).row b)` for all `a + b = n` implies vanishing of `H^a((K C).row b)`.
-/

@[expose] public section

open CategoryTheory Limits TensorProduct KaehlerDifferential
open AlgebraicGeometry.Cohomology.BicomplexHomology
open AlgebraicGeometry.Cohomology.BicomplexHomology.CochainBicomplex
open AlgebraicGeometry.Cohomology.CartierMap
open AlgebraicGeometry.Cohomology.CartierIsomorphism
open AlgebraicGeometry.Cohomology.WittLift
open AlgebraicGeometry.Cohomology.DeligneSplittings
open AlgebraicGeometry.Cohomology.DeligneCup

universe u

namespace AlgebraicGeometry.Cohomology.DeligneBicomplex

section SimplicialDeligneIllusie

/-- Simplicial data of a finite affine `W₂(κ)`-lifted open cover equipped with compatible local
Frobenius lifts and a `1`-cocycle of transition units (for an invertible sheaf `N`). -/
structure W2Cover (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] (d m : ℕ) where
  /-- The `W2 κ p`-algebra of sections on the intersection indexed by `σ`. -/
  BW : ∀ {a : ℕ}, (Fin (a + 1) → Fin m) → Type u
  /-- The `κ`-algebra of sections on the mod-`p` intersection indexed by `σ`. -/
  B : ∀ {a : ℕ}, (Fin (a + 1) → Fin m) → Type u
  /-- Commutative ring structure on `BW σ`. -/
  [commRingBW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), CommRing (BW σ)]
  /-- Commutative ring structure on `B σ`. -/
  [commRingB : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), CommRing (B σ)]
  /-- `W2 κ p`-algebra structure on `BW σ`. -/
  [algW2 : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Algebra (W2 κ p) (BW σ)]
  /-- `κ`-algebra structure on `B σ`. -/
  [algK : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Algebra κ (B σ)]
  /-- `BW σ`-algebra structure on `B σ` given by reduction modulo `p`. -/
  [algBWB : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Algebra (BW σ) (B σ)]
  /-- Smoothness of `BW σ` over `W2 κ p`. -/
  [smoothBW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Algebra.Smooth (W2 κ p) (BW σ)]
  /-- `BW σ` is a `W2 κ p`-lift of `B σ`. -/
  hpush : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), IsW2Lift κ p (BW σ) (B σ)
  /-- Relative dimension bound: differential `b`-forms vanish for `b > d`. -/
  hvanish : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m) (b : ℕ), d < b →
    Subsingleton ↥(⋀[B σ]^b Ω[B σ⁄κ])
  /-- Restriction maps on `W2 κ p`-algebras along simplex inclusions. -/
  resW : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m),
    Set.range σ₁ ⊆ Set.range σ₂ → BW σ₁ →ₐ[W2 κ p] BW σ₂
  /-- Restriction maps on `κ`-algebras along simplex inclusions. -/
  res : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m),
    Set.range σ₁ ⊆ Set.range σ₂ → B σ₁ →ₐ[κ] B σ₂
  /-- Compatibility of restrictions with reduction modulo `p`. -/
  res_comm : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m)
    (h : Set.range σ₁ ⊆ Set.range σ₂) (x : BW σ₁),
    algebraMap (BW σ₂) (B σ₂) (resW σ₁ σ₂ h x) = res σ₁ σ₂ h (algebraMap (BW σ₁) (B σ₁) x)
  /-- Functoriality of `res` on identity. -/
  res_id : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m) (x : B σ), res σ σ Set.Subset.rfl x = x
  /-- Functoriality of `res` on composition. -/
  res_comp : ∀ {a₁ a₂ a₃ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m)
    (σ₃ : Fin (a₃ + 1) → Fin m) (h₁₂ : Set.range σ₁ ⊆ Set.range σ₂)
    (h₂₃ : Set.range σ₂ ⊆ Set.range σ₃) (x : B σ₁),
    res σ₂ σ₃ h₂₃ (res σ₁ σ₂ h₁₂ x) = res σ₁ σ₃ (h₁₂.trans h₂₃) x
  /-- Local Frobenius lifts attached to each vertex `r` of a simplex `σ`. -/
  FW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Fin (a + 1) → FrobLift κ p (BW σ) (B σ)
  /-- Compatibility of vertex Frobenius lifts under restrictions. -/
  FW_nat : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m)
    (h : Set.range σ₁ ⊆ Set.range σ₂) (r₁ : Fin (a₁ + 1)) (r₂ : Fin (a₂ + 1)),
    σ₁ r₁ = σ₂ r₂ → ∀ x : W2FrobTwist κ p (BW σ₁),
      (FW σ₂ r₂).toAlgHom (W2FrobTwist.map (resW σ₁ σ₂ h) x) =
        resW σ₁ σ₂ h ((FW σ₁ r₁).toAlgHom x)
  /-- Transition `1`-cocycle units `u_{σ r, σ s} ∈ (B σ)ˣ` comparing vertex `r` to vertex `s`. -/
  cocycle : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Fin (a + 1) → Fin (a + 1) → (B σ)ˣ
  /-- Reflexivity of the transition cocycle. -/
  cocycle_self : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m) (r : Fin (a + 1)), cocycle σ r r = 1
  /-- Multiplicative `1`-cocycle condition. -/
  cocycle_mul : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m) (r s t : Fin (a + 1)),
    cocycle σ r s * cocycle σ s t = cocycle σ r t
  /-- Compatibility of the transition cocycle with restrictions. -/
  cocycle_nat : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m)
    (h : Set.range σ₁ ⊆ Set.range σ₂) (r₁ s₁ : Fin (a₁ + 1)) (r₂ s₂ : Fin (a₂ + 1)),
    σ₁ r₁ = σ₂ r₂ → σ₁ s₁ = σ₂ s₂ →
    res σ₁ σ₂ h (cocycle σ₁ r₁ s₁ : B σ₁) = (cocycle σ₂ r₂ s₂ : B σ₂)

attribute [instance] W2Cover.commRingBW W2Cover.commRingB W2Cover.algW2
  W2Cover.algK W2Cover.algBWB W2Cover.smoothBW

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
variable {d m : ℕ}

/-- The `r`-th face of an `(a + 1)`-simplex `τ : Fin (a + 2) → Fin m`. -/
abbrev simplexFace {a : ℕ} (τ : Fin (a + 2) → Fin m) (r : Fin (a + 2)) :
    Fin (a + 1) → Fin m :=
  τ ∘ r.succAbove

/-- The range of a face is contained in the range of the ambient simplex. -/
lemma range_simplexFace_subset {a : ℕ} (τ : Fin (a + 2) → Fin m) (r : Fin (a + 2)) :
    Set.range (simplexFace τ r) ⊆ Set.range τ :=
  Set.range_comp_subset_range r.succAbove τ

/-- The back `a`-face of an `(a + k)`-simplex `τ : Fin (a + k + 1) → Fin m`. -/
abbrev simplexBack {a k : ℕ} (τ : Fin (a + k + 1) → Fin m) : Fin (a + 1) → Fin m :=
  fun i ↦ τ ⟨k + i.1, by omega⟩

/-- The range of the back face is contained in the range of the ambient simplex. -/
lemma range_simplexBack_subset {a k : ℕ} (τ : Fin (a + k + 1) → Fin m) :
    Set.range (simplexBack (a := a) (k := k) τ) ⊆ Set.range τ := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨k + i.1, by omega⟩, rfl⟩

private lemma smooth_B_of_cover (C : W2Cover κ p d m) {a : ℕ} (σ : Fin (a + 1) → Fin m) :
    Algebra.Smooth κ (C.B σ) := by
  let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let _ : Algebra (W2 κ p) (C.B σ) := ((algebraMap κ (C.B σ)).comp (w2ToRing p κ)).toAlgebra
  have _ : IsScalarTower (W2 κ p) κ (C.B σ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := C.hpush σ
  exact Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv (W2 κ p) κ (C.BW σ) (C.B σ))

private lemma mapExteriorGraded_res_comp (C : W2Cover κ p d m) {a₁ a₂ a₃ : ℕ}
    (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m) (σ₃ : Fin (a₃ + 1) → Fin m)
    (h₁₂ : Set.range σ₁ ⊆ Set.range σ₂) (h₂₃ : Set.range σ₂ ⊆ Set.range σ₃) (b : ℕ)
    (x : ↥(⋀[C.B σ₁]^b Ω[C.B σ₁⁄κ])) :
    mapExteriorGraded (C.res σ₂ σ₃ h₂₃) b (mapExteriorGraded (C.res σ₁ σ₂ h₁₂) b x) =
      mapExteriorGraded (C.res σ₁ σ₃ (h₁₂.trans h₂₃)) b x := by
  have hcomp : (C.res σ₂ σ₃ h₂₃).comp (C.res σ₁ σ₂ h₁₂) = C.res σ₁ σ₃ (h₁₂.trans h₂₃) :=
    AlgHom.ext fun r ↦ C.res_comp σ₁ σ₂ σ₃ h₁₂ h₂₃ r
  rw [← hcomp]
  exact Subtype.ext
    (AlgHom.congr_fun (mapExterior_comp (C.res σ₂ σ₃ h₂₃) (C.res σ₁ σ₂ h₁₂)) x.1).symm

private lemma mapExteriorGraded_frobTwist_res_comp (C : W2Cover κ p d m) {a₁ a₂ a₃ : ℕ}
    (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m) (σ₃ : Fin (a₃ + 1) → Fin m)
    (h₁₂ : Set.range σ₁ ⊆ Set.range σ₂) (h₂₃ : Set.range σ₂ ⊆ Set.range σ₃) (b : ℕ)
    (x : ↥(⋀[FrobTwist κ p (C.B σ₁)]^b Ω[FrobTwist κ p (C.B σ₁)⁄κ])) :
    mapExteriorGraded (frobTwistMap κ p (C.res σ₂ σ₃ h₂₃)) b
        (mapExteriorGraded (frobTwistMap κ p (C.res σ₁ σ₂ h₁₂)) b x) =
      mapExteriorGraded (frobTwistMap κ p (C.res σ₁ σ₃ (h₁₂.trans h₂₃))) b x := by
  have hcomp : (frobTwistMap κ p (C.res σ₂ σ₃ h₂₃)).comp (frobTwistMap κ p (C.res σ₁ σ₂ h₁₂)) =
      frobTwistMap κ p (C.res σ₁ σ₃ (h₁₂.trans h₂₃)) :=
    AlgHom.ext fun r ↦ FrobTwist.ext (C.res_comp σ₁ σ₂ σ₃ h₁₂ h₂₃ r.val)
  rw [← hcomp]
  exact Subtype.ext (AlgHom.congr_fun (mapExterior_comp _ _) x.1).symm

private lemma mapExteriorGraded_frobTwist_res_id (C : W2Cover κ p d m) {a : ℕ}
    (σ : Fin (a + 1) → Fin m) (b : ℕ)
    (x : ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ])) :
    mapExteriorGraded (frobTwistMap κ p (C.res σ σ Set.Subset.rfl)) b x = x := by
  have hid : frobTwistMap κ p (C.res σ σ Set.Subset.rfl) = AlgHom.id κ (FrobTwist κ p (C.B σ)) :=
    AlgHom.ext fun r ↦ FrobTwist.ext (C.res_id σ r.val)
  rw [hid]
  exact Subtype.ext (AlgHom.congr_fun (mapExterior_id (R := κ) (A := FrobTwist κ p (C.B σ))) x.1)

private lemma mapExteriorGraded_frobTwist_res_congr (C : W2Cover κ p d m) {a₁ a₂ : ℕ}
    {σ₁ σ₁' : Fin (a₁ + 1) → Fin m} (hσ : σ₁ = σ₁') (σ₂ : Fin (a₂ + 1) → Fin m)
    (h₁ : Set.range σ₁ ⊆ Set.range σ₂) (h₁' : Set.range σ₁' ⊆ Set.range σ₂) (b : ℕ)
    (c : ∀ σ : Fin (a₁ + 1) → Fin m,
      ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ])) :
    mapExteriorGraded (frobTwistMap κ p (C.res σ₁ σ₂ h₁)) b (c σ₁) =
      mapExteriorGraded (frobTwistMap κ p (C.res σ₁' σ₂ h₁')) b (c σ₁') := by
  subst hσ; rfl

private lemma frobTwist_smul_comm_base (B : Type u) [CommRing B] [Algebra κ B] (b : ℕ)
    (u : FrobTwist κ p B) (s : κ) (w : ↥(⋀[FrobTwist κ p B]^b Ω[FrobTwist κ p B⁄κ])) :
    u • (s • w) = s • (u • w) :=
  Subtype.ext (smul_comm s u w.1).symm

private lemma frobTwist_smul_comm_ext (B : Type u) [CommRing B] [Algebra κ B] (b : ℕ)
    (u : FrobTwist κ p B) (s : κ) (w : ↥(⋀[B]^b Ω[B⁄κ])) :
    u • (s • w) = s • (u • w) := by
  apply Subtype.ext
  simp only [frobTwist_smul_exteriorPower, Submodule.coe_smul, Submodule.coe_smul_of_tower]
  rw [← algebraMap_smul B s, smul_comm, algebraMap_smul]

private lemma fin_ne_last_of_le_fin {a : ℕ} {r : Fin (a + 3)} {s : Fin (a + 2)}
    (hrs : (r : ℕ) ≤ (s : ℕ)) : r ≠ Fin.last (a + 2) := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega

private lemma succAbove_succAbove_of_le {a : ℕ} (r : Fin (a + 3)) (s : Fin (a + 2))
    (hrs : (r : ℕ) ≤ (s : ℕ)) (j : Fin (a + 1)) :
    s.succ.succAbove ((r.castPred (fin_ne_last_of_le_fin hrs)).succAbove j) =
      r.succAbove (s.succAbove j) := by
  ext
  dsimp only [Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def] <;> omega

private lemma double_sum_succAbove_eq_zero {M : Type u} [AddCommGroup M] [Module κ M] {a : ℕ}
    (g : Fin (a + 3) → Fin (a + 2) → M)
    (hpair : ∀ (r : Fin (a + 3)) (s : Fin (a + 2)) (hrs : (r : ℕ) ≤ (s : ℕ)),
      g s.succ (r.castPred (fin_ne_last_of_le_fin hrs)) = g r s) :
    (∑ r : Fin (a + 3), ∑ s : Fin (a + 2), (-1 : κ) ^ ((r : ℕ) + (s : ℕ)) • g r s) = 0 := by
  rw [← Fintype.sum_prod_type']
  let P := Fin (a + 3) × Fin (a + 2)
  let upper : Finset P := Finset.univ.filter fun q : P ↦ (q.1 : ℕ) ≤ (q.2 : ℕ)
  let lower : Finset P := Finset.univ.filter fun q : P ↦ ¬((q.1 : ℕ) ≤ (q.2 : ℕ))
  have hdisj : Disjoint upper lower := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : upper ∪ lower = Finset.univ := Finset.filter_union_filter_not_eq _ _
  rw [← hunion, Finset.sum_union hdisj]
  have hbij : (∑ q ∈ lower, (-1 : κ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) • g q.1 q.2) =
      -(∑ q ∈ upper, (-1 : κ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) • g q.1 q.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q hq ↦ (q.2.castSucc, q.1.pred (by
      have hnot := (Finset.mem_filter.mp hq).2; intro h0; simp [h0] at hnot)))
      ?_ ?_ ?_ ?_
    · intro q hq
      have hgt : (q.2 : ℕ) < (q.1 : ℕ) := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · intro q₁ hq₁ q₂ hq₂ heq
      have hgt₁ : (q₁.2 : ℕ) < (q₁.1 : ℕ) := Nat.lt_of_not_ge (Finset.mem_filter.mp hq₁).2
      have hgt₂ : (q₂.2 : ℕ) < (q₂.1 : ℕ) := Nat.lt_of_not_ge (Finset.mem_filter.mp hq₂).2
      have hfst : q₁.2.castSucc = q₂.2.castSucc := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      ext
      · have h1 := congrArg Fin.val hsnd; simp only [Fin.val_pred] at h1; omega
      · simpa only [Fin.val_castSucc] using congrArg Fin.val hfst
    · intro q hq
      have hle : (q.1 : ℕ) ≤ (q.2 : ℕ) := (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.succ, q.1.castPred (fin_ne_last_of_le_fin hle)), ?_, ?_⟩
      · have hcp : (q.1.castPred (fin_ne_last_of_le_fin hle) : ℕ) = (q.1 : ℕ) := rfl
        simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, hcp]
        omega
      · ext <;> simp
    · intro q hq
      have hgt : (q.2 : ℕ) < (q.1 : ℕ) := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      have hne0 : q.1 ≠ 0 := by intro h0; simp [h0] at hgt
      have hle : (q.2.castSucc : ℕ) ≤ (q.1.pred hne0 : ℕ) := by
        simp only [Fin.val_castSucc, Fin.val_pred]; omega
      have hval := hpair q.2.castSucc (q.1.pred hne0) hle
      have hq1 : (q.1.pred hne0).succ = q.1 := Fin.succ_pred _ _
      have hq2 : q.2.castSucc.castPred (fin_ne_last_of_le_fin hle) = q.2 := Fin.castPred_castSucc
      rw [hq1, hq2] at hval
      rw [hval]
      have hexp : (q.1 : ℕ) + (q.2 : ℕ) =
          ((q.2.castSucc : ℕ) + (q.1.pred hne0 : ℕ)) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_pred]; omega
      rw [hexp, pow_succ, mul_neg, mul_one, neg_smul]
  rw [hbij, add_neg_cancel]

/-- Horizontal Čech differential of `K C` at bidegree `(a, b)`. -/
noncomputable def dhK (C : W2Cover κ p d m) (a b : ℕ) :
    ModuleCat.of κ
      (∀ σ : Fin (a + 1) → Fin m, ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ])) ⟶
    ModuleCat.of κ
      (∀ σ : Fin (a + 2) → Fin m, ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ])) :=
  ModuleCat.ofHom
    { toFun := fun c τ ↦ ∑ r : Fin (a + 2), (-1 : κ) ^ (r : ℕ) •
        (⟨(C.cocycle τ (r.succAbove 0) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
          mapExteriorGraded
            (frobTwistMap κ p (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r))) b
            (c (simplexFace τ r))
      map_add' := fun c₁ c₂ ↦ by
        funext τ; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun s c ↦ by
        funext τ; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [frobTwist_smul_comm_base (C.B τ) b, smul_comm ((-1 : κ) ^ (r : ℕ)) s] }

private lemma dhK_apply (C : W2Cover κ p d m) (a b : ℕ)
    (c : ∀ σ : Fin (a + 1) → Fin m,
      ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ]))
    (τ : Fin (a + 2) → Fin m) :
    (dhK C a b).hom c τ =
      ∑ r : Fin (a + 2), (-1 : κ) ^ (r : ℕ) •
        (⟨(C.cocycle τ (r.succAbove 0) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
          mapExteriorGraded (frobTwistMap κ p (C.res (simplexFace τ r) τ
            (range_simplexFace_subset τ r))) b (c (simplexFace τ r)) := rfl

private lemma dhK_comp_dh_term (C : W2Cover κ p d m) (a b : ℕ)
    (c : ∀ σ : Fin (a + 1) → Fin m,
      ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ]))
    (μ : Fin (a + 3) → Fin m) (r : Fin (a + 3)) (s : Fin (a + 2)) :
    (-1 : κ) ^ (r : ℕ) •
      (⟨(C.cocycle μ (r.succAbove 0) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
      mapExteriorGraded
        (frobTwistMap κ p (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r))) b
        ((-1 : κ) ^ (s : ℕ) •
          ((⟨(C.cocycle (simplexFace μ r) (s.succAbove 0) 0 : C.B (simplexFace μ r))⟩ :
              FrobTwist κ p (C.B (simplexFace μ r))) •
            mapExteriorGraded (frobTwistMap κ p
              (C.res (simplexFace (simplexFace μ r) s) (simplexFace μ r)
                (range_simplexFace_subset _ s))) b
              (c (simplexFace (simplexFace μ r) s)))) =
    (-1 : κ) ^ ((r : ℕ) + (s : ℕ)) •
      ((⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
        mapExteriorGraded (frobTwistMap κ p
          (C.res (simplexFace (simplexFace μ r) s) μ
            ((range_simplexFace_subset (simplexFace μ r) s).trans
              (range_simplexFace_subset μ r)))) b
          (c (simplexFace (simplexFace μ r) s))) := by
  have hsm1 : mapExteriorGraded
      (frobTwistMap κ p (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r))) b
      ((⟨(C.cocycle (simplexFace μ r) (s.succAbove 0) 0 : C.B (simplexFace μ r))⟩ :
          FrobTwist κ p (C.B (simplexFace μ r))) •
        mapExteriorGraded (frobTwistMap κ p
          (C.res (simplexFace (simplexFace μ r) s) (simplexFace μ r)
            (range_simplexFace_subset _ s))) b
          (c (simplexFace (simplexFace μ r) s))) =
      (⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ)⟩ :
          FrobTwist κ p (C.B μ)) •
        mapExteriorGraded (frobTwistMap κ p
          (C.res (simplexFace (simplexFace μ r) s) μ
            ((range_simplexFace_subset (simplexFace μ r) s).trans
              (range_simplexFace_subset μ r)))) b
          (c (simplexFace (simplexFace μ r) s)) := by
    have hnat := C.cocycle_nat (simplexFace μ r) μ (range_simplexFace_subset μ r)
      (s.succAbove 0) 0 (r.succAbove (s.succAbove 0)) (r.succAbove 0) rfl rfl
    have hcomp := mapExteriorGraded_frobTwist_res_comp C
      (simplexFace (simplexFace μ r) s) (simplexFace μ r) μ
      (range_simplexFace_subset (simplexFace μ r) s) (range_simplexFace_subset μ r) b
      (c (simplexFace (simplexFace μ r) s))
    apply Subtype.ext
    rw [coe_mapExteriorGraded_apply, Submodule.coe_smul, mapExterior_smul]
    have hf : frobTwistMap κ p (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r))
        ⟨(C.cocycle (simplexFace μ r) (s.succAbove 0) 0 : C.B (simplexFace μ r))⟩ =
        ⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ)⟩ :=
      FrobTwist.ext hnat
    rw [hf, Submodule.coe_smul]; congr 1; exact congrArg Subtype.val hcomp
  have hmul : (⟨(C.cocycle μ (r.succAbove 0) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) *
      ⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ)⟩ =
      ⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) 0 : C.B μ)⟩ := by
    apply FrobTwist.ext
    change (C.cocycle μ (r.succAbove 0) 0 : C.B μ) *
        (C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ) = _
    rw [mul_comm, ← Units.val_mul, C.cocycle_mul]
  rw [map_smul, hsm1, frobTwist_smul_comm_base (C.B μ) b, smul_smul, ← pow_add,
    ← mul_smul, hmul]

private lemma dhK_comp_dh_row (C : W2Cover κ p d m) (a b : ℕ)
    (c : ∀ σ : Fin (a + 1) → Fin m,
      ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ]))
    (μ : Fin (a + 3) → Fin m) (r : Fin (a + 3)) :
    (-1 : κ) ^ (r : ℕ) •
      (⟨(C.cocycle μ (r.succAbove 0) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
      mapExteriorGraded
        (frobTwistMap κ p (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r))) b
        ((dhK C a b).hom c (simplexFace μ r)) =
    ∑ s : Fin (a + 2), (-1 : κ) ^ ((r : ℕ) + (s : ℕ)) •
      ((⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
        mapExteriorGraded (frobTwistMap κ p
          (C.res (simplexFace (simplexFace μ r) s) μ
            ((range_simplexFace_subset (simplexFace μ r) s).trans
              (range_simplexFace_subset μ r)))) b
          (c (simplexFace (simplexFace μ r) s))) := by
  rw [dhK_apply, map_sum, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ dhK_comp_dh_term C a b c μ r s

/-- Successive horizontal Čech differentials of `K C` compose to zero. -/
lemma dhK_comp_dh (C : W2Cover κ p d m) (a b : ℕ) :
    dhK C a b ≫ dhK C (a + 1) b = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ funext fun μ ↦ ?_
  change (∑ r : Fin (a + 3), (-1 : κ) ^ (r : ℕ) •
    (⟨(C.cocycle μ (r.succAbove 0) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
      mapExteriorGraded
        (frobTwistMap κ p (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r))) b
        ((dhK C a b).hom c (simplexFace μ r))) = 0
  refine (Finset.sum_congr rfl fun r _ ↦ dhK_comp_dh_row C a b c μ r).trans ?_
  refine double_sum_succAbove_eq_zero _ fun r s hrs ↦ ?_
  have hsim : simplexFace (simplexFace μ s.succ) (r.castPred (fin_ne_last_of_le_fin hrs)) =
      simplexFace (simplexFace μ r) s := by
    funext j; exact congrArg μ (succAbove_succAbove_of_le r s hrs j)
  exact congrArg₂ (· • ·)
    (by rw [succAbove_succAbove_of_le r s hrs 0])
    (mapExteriorGraded_frobTwist_res_congr C hsim μ _ _ b c)

/-- The Frobenius-twisted Čech–forms bicomplex `K C` (with zero vertical differential), whose
`b`-th row computes `H^*(X, Ω^b_{X/κ} ⊗ N)` (up to Frobenius twist of `κ`-scalars). -/
noncomputable def K (C : W2Cover κ p d m) : CochainBicomplex κ where
  X a b := ModuleCat.of κ
    (∀ σ : Fin (a + 1) → Fin m, ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ]))
  dh a b := dhK C a b
  dv _ _ := 0
  dh_comp_dh a b := dhK_comp_dh C a b
  dv_comp_dv _ _ := comp_zero
  dh_comp_dv _ _ := by rw [comp_zero, zero_comp]

/-- The vertical differential of `K C` is zero. -/
@[simp]
lemma K_dv (C : W2Cover κ p d m) (a b : ℕ) : (K C).dv a b = 0 := rfl

/-- Horizontal Čech differential of `L C` at bidegree `(a, b)`. -/
noncomputable def dhL (C : W2Cover κ p d m) (a b : ℕ) :
    ModuleCat.of κ (∀ σ : Fin (a + 1) → Fin m, ↥(⋀[C.B σ]^b Ω[C.B σ⁄κ])) ⟶
    ModuleCat.of κ (∀ σ : Fin (a + 2) → Fin m, ↥(⋀[C.B σ]^b Ω[C.B σ⁄κ])) :=
  ModuleCat.ofHom
    { toFun := fun c τ ↦ ∑ r : Fin (a + 2), (-1 : κ) ^ (r : ℕ) •
        (⟨(C.cocycle τ (r.succAbove 0) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
          mapExteriorGraded (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r)) b
            (c (simplexFace τ r))
      map_add' := fun c₁ c₂ ↦ by
        funext τ; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun s c ↦ by
        funext τ; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [frobTwist_smul_comm_ext (C.B τ) b, smul_comm ((-1 : κ) ^ (r : ℕ)) s] }

/-- Vertical de Rham differential of `L C` at bidegree `(a, b)`. -/
noncomputable def dvL (C : W2Cover κ p d m) (a b : ℕ) :
    ModuleCat.of κ (∀ σ : Fin (a + 1) → Fin m, ↥(⋀[C.B σ]^b Ω[C.B σ⁄κ])) ⟶
    ModuleCat.of κ (∀ σ : Fin (a + 1) → Fin m, ↥(⋀[C.B σ]^(b + 1) Ω[C.B σ⁄κ])) :=
  ModuleCat.ofHom
    { toFun := fun c σ ↦ deRhamGradedDiff κ (C.B σ) b (c σ)
      map_add' := fun c₁ c₂ ↦ by funext σ; exact (deRhamGradedDiff κ (C.B σ) b).map_add _ _
      map_smul' := fun s c ↦ by funext σ; exact (deRhamGradedDiff κ (C.B σ) b).map_smul s (c σ) }

/-- Successive horizontal Čech differentials of `L C` compose to zero. -/
lemma dhL_comp_dh (C : W2Cover κ p d m) (a b : ℕ) :
    dhL C a b ≫ dhL C (a + 1) b = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ funext fun μ ↦ ?_
  have hrow : ∀ r : Fin (a + 3),
      (-1 : κ) ^ (r : ℕ) •
        (⟨(C.cocycle μ (r.succAbove 0) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
        mapExteriorGraded (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r)) b
          ((dhL C a b).hom c (simplexFace μ r)) =
      ∑ s : Fin (a + 2), (-1 : κ) ^ ((r : ℕ) + (s : ℕ)) •
        ((⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) •
          mapExteriorGraded
            (C.res (simplexFace (simplexFace μ r) s) μ
              ((range_simplexFace_subset (simplexFace μ r) s).trans
                (range_simplexFace_subset μ r))) b
            (c (simplexFace (simplexFace μ r) s))) := fun r ↦ by
    change (-1 : κ) ^ (r : ℕ) • _ • mapExteriorGraded _ b (∑ s : Fin (a + 2), _) = _
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul]
    let w : ↥(⋀[C.B μ]^b Ω[C.B μ⁄κ]) :=
      mapExteriorGraded
        (C.res (simplexFace (simplexFace μ r) s) μ
          ((range_simplexFace_subset (simplexFace μ r) s).trans
            (range_simplexFace_subset μ r))) b
        (c (simplexFace (simplexFace μ r) s))
    have hsm1 : mapExteriorGraded (C.res (simplexFace μ r) μ (range_simplexFace_subset μ r)) b
        ((⟨(C.cocycle (simplexFace μ r) (s.succAbove 0) 0 : C.B (simplexFace μ r))⟩ :
            FrobTwist κ p (C.B (simplexFace μ r))) •
          mapExteriorGraded
            (C.res (simplexFace (simplexFace μ r) s) (simplexFace μ r)
              (range_simplexFace_subset _ s)) b
            (c (simplexFace (simplexFace μ r) s))) =
        (⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ)⟩ :
            FrobTwist κ p (C.B μ)) • w := by
      have hnat := C.cocycle_nat (simplexFace μ r) μ (range_simplexFace_subset μ r)
        (s.succAbove 0) 0 (r.succAbove (s.succAbove 0)) (r.succAbove 0) rfl rfl
      have hcomp := mapExteriorGraded_res_comp C
        (simplexFace (simplexFace μ r) s) (simplexFace μ r) μ
        (range_simplexFace_subset (simplexFace μ r) s) (range_simplexFace_subset μ r) b
        (c (simplexFace (simplexFace μ r) s))
      apply Subtype.ext
      simp only [coe_mapExteriorGraded_apply, frobTwist_smul_exteriorPower, Submodule.coe_smul]
      rw [mapExterior_smul, map_pow, hnat]
      congr 1; exact congrArg Subtype.val hcomp
    have hmul : (⟨(C.cocycle μ (r.succAbove 0) 0 : C.B μ)⟩ : FrobTwist κ p (C.B μ)) *
        ⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ)⟩ =
        ⟨(C.cocycle μ (r.succAbove (s.succAbove 0)) 0 : C.B μ)⟩ := by
      apply FrobTwist.ext
      change (C.cocycle μ (r.succAbove 0) 0 : C.B μ) *
          (C.cocycle μ (r.succAbove (s.succAbove 0)) (r.succAbove 0) : C.B μ) = _
      rw [mul_comm, ← Units.val_mul, C.cocycle_mul]
    rw [hsm1, frobTwist_smul_comm_ext (C.B μ) b, smul_smul, ← pow_add, ← mul_smul, hmul]
  change (∑ r : Fin (a + 3), _) = 0
  refine (Finset.sum_congr rfl fun r _ ↦ hrow r).trans ?_
  refine double_sum_succAbove_eq_zero _ fun r s hrs ↦ ?_
  have hsim : simplexFace (simplexFace μ s.succ) (r.castPred (fin_ne_last_of_le_fin hrs)) =
      simplexFace (simplexFace μ r) s := by
    funext j; exact congrArg μ (succAbove_succAbove_of_le r s hrs j)
  rw [succAbove_succAbove_of_le r s hrs 0]
  congr 1
  generalize (range_simplexFace_subset (simplexFace μ s.succ)
    (r.castPred (fin_ne_last_of_le_fin hrs))).trans (range_simplexFace_subset μ s.succ) = h1'
  generalize (range_simplexFace_subset (simplexFace μ r) s).trans
    (range_simplexFace_subset μ r) = h2'
  revert h1' h2'; rw [hsim]; intro _ _; rfl

/-- Successive vertical de Rham differentials of `L C` compose to zero. -/
lemma dvL_comp_dv (C : W2Cover κ p d m) (a b : ℕ) :
    dvL C a b ≫ dvL C a (b + 1) = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ funext fun σ ↦ Subtype.ext (deRhamDiff_deRhamDiff (c σ).1)

/-- The horizontal Čech and vertical de Rham differentials of `L C` commute. -/
lemma dhL_comp_dv (C : W2Cover κ p d m) (a b : ℕ) :
    dhL C a b ≫ dvL C (a + 1) b = dvL C a b ≫ dhL C a (b + 1) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ funext fun τ ↦ ?_
  change deRhamGradedDiff κ (C.B τ) b (∑ r : Fin (a + 2), _) = ∑ r : Fin (a + 2), _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, deRhamGradedDiff_frobTwist_smul]
  congr 2
  exact Subtype.ext (mapExterior_deRhamDiff (C.res (simplexFace τ r) τ
    (range_simplexFace_subset τ r)) (c (simplexFace τ r)).1).symm

/-- The Čech–de Rham bicomplex `L C` twisted by the `p`-th power of the cocycle (`N^{⊗ p}`). -/
noncomputable def L (C : W2Cover κ p d m) : CochainBicomplex κ where
  X a b := ModuleCat.of κ
    (∀ σ : Fin (a + 1) → Fin m, ↥(⋀[C.B σ]^b Ω[C.B σ⁄κ]))
  dh a b := dhL C a b
  dv a b := dvL C a b
  dh_comp_dh a b := dhL_comp_dh C a b
  dv_comp_dv a b := dvL_comp_dv C a b
  dh_comp_dv a b := dhL_comp_dv C a b

private lemma antiAwProd_smul_base (C : W2Cover κ p d m) {a : ℕ}
    (σ : Fin (a + 1) → Fin m) (b k : ℕ) (F : Fin (k + 1) → FrobLift κ p (C.BW σ) (C.B σ))
    (s : κ) (w : ↥(⋀[FrobTwist κ p (C.B σ)]^b Ω[FrobTwist κ p (C.B σ)⁄κ])) :
    antiAwProd κ p (C.hpush σ) b k F (s • w) = s • antiAwProd κ p (C.hpush σ) b k F w := by
  have hs : s • w = algebraMap κ (FrobTwist κ p (C.B σ)) s • w := (algebraMap_smul _ s w).symm
  rw [hs, map_smul]
  apply Subtype.ext
  simp only [frobTwist_smul_exteriorPower, Submodule.coe_smul, Submodule.coe_smul_of_tower]
  have hval : (algebraMap κ (FrobTwist κ p (C.B σ)) s).val ^ p = algebraMap κ (C.B σ) s := by
    change (algebraMap κ (C.B σ) ((frobeniusEquiv κ p).symm s)) ^ p = algebraMap κ (C.B σ) s
    rw [← map_pow]
    exact congrArg (algebraMap κ (C.B σ)) ((frobeniusEquiv κ p).apply_symm_apply s)
  rw [hval, algebraMap_smul]

/-- Component `(a, b) → (a + k, b - k)` of the Deligne–Illusie morphism `K C → L C`. -/
private noncomputable def psiComp (C : W2Cover κ p d m) (a b k : ℕ) (_hkb : k ≤ b)
    (c : (K C).X a b) : (L C).X (a + k) (b - k) :=
  fun τ ↦
    (-1 : κ) ^ (a * k) •
      (⟨(C.cocycle τ ⟨k, by omega⟩ 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
          (mapExteriorGraded
            (frobTwistMap κ p (C.res (simplexBack (a := a) (k := k) τ) τ
              (range_simplexBack_subset τ))) b
            (c (simplexBack (a := a) (k := k) τ)))

private lemma psiComp_add (C : W2Cover κ p d m) (a b k : ℕ) (hkb : k ≤ b)
    (c₁ c₂ : (K C).X a b) :
    psiComp C a b k hkb (c₁ + c₂) = psiComp C a b k hkb c₁ + psiComp C a b k hkb c₂ := by
  funext τ
  change (-1 : κ) ^ (a * k) • _ • antiAwProd _ _ _ _ _ _ (mapExteriorGraded _ b (c₁ _ + c₂ _)) =
    psiComp C a b k hkb c₁ τ + psiComp C a b k hkb c₂ τ
  rw [map_add, map_add, smul_add, smul_add]; rfl

private lemma psiComp_smul (C : W2Cover κ p d m) (a b k : ℕ) (hkb : k ≤ b)
    (s : κ) (c : (K C).X a b) :
    psiComp C a b k hkb (s • c) = s • psiComp C a b k hkb c := by
  funext τ
  change (-1 : κ) ^ (a * k) • _ • antiAwProd _ _ _ _ _ _ (mapExteriorGraded _ b (s • c _)) =
    s • psiComp C a b k hkb c τ
  rw [map_smul, antiAwProd_smul_base, frobTwist_smul_comm_ext (C.B τ) (b - k),
    smul_comm ((-1 : κ) ^ (a * k)) s]; rfl

private lemma psiComp_zero (C : W2Cover κ p d m) (a b k : ℕ) (hkb : k ≤ b) :
    psiComp C a b k hkb 0 = 0 := by
  funext τ
  change (-1 : κ) ^ (a * k) • _ • antiAwProd _ _ _ _ _ _ (mapExteriorGraded _ b 0) = 0
  rw [map_zero, map_zero, smul_zero, smul_zero]

private lemma psiComp_cast_apply (C : W2Cover κ p d m) (a b k : ℕ) (hkb : k ≤ b)
    {p' q' : ℕ} (hp : a + k = p') (hq : b - k = q') (c : (K C).X a b)
    (τ : Fin (p' + 1) → Fin m) :
    ((hp ▸ hq ▸ psiComp C a b k hkb c : (L C).X p' q') τ).1 =
      ((-1 : κ) ^ (a * k) •
        (⟨(C.cocycle τ ⟨k, by omega⟩ 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
          antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
            (mapExteriorGraded
              (frobTwistMap κ p (C.res (fun i : Fin (a + 1) ↦ τ ⟨k + i.1, by omega⟩) τ
                (by rintro _ ⟨i, rfl⟩; exact ⟨⟨k + i.1, by omega⟩, rfl⟩))) b
              (c (fun i : Fin (a + 1) ↦ τ ⟨k + i.1, by omega⟩)))).1 := by
  subst hp; subst hq; rfl

private lemma psiComp_dhL (C : W2Cover κ p d m) (a b k : ℕ) (hkb : k ≤ b) (c : (K C).X a b)
    (τ : Fin (a + k + 2) → Fin m) :
    ((L C).dh (a + k) (b - k) (psiComp C a b k hkb c) τ).1 =
      ∑ r : Fin (a + k + 2), (-1 : κ) ^ ((r : ℕ) + a * k) •
        ((⟨(C.cocycle τ (r.succAbove ⟨k, by omega⟩) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
          antiAwProd κ p (C.hpush τ) b k
            (fun i ↦ C.FW τ (r.succAbove ⟨i.1, by omega⟩))
            (mapExteriorGraded (frobTwistMap κ p
              (C.res (simplexBack (a := a) (k := k) (simplexFace τ r)) τ
                ((range_simplexBack_subset (simplexFace τ r)).trans
                  (range_simplexFace_subset τ r)))) b
              (c (simplexBack (a := a) (k := k) (simplexFace τ r))))).1 := by
  change (∑ r : Fin (a + k + 2), (-1 : κ) ^ (r : ℕ) •
    (⟨(C.cocycle τ (r.succAbove 0) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
      mapExteriorGraded (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r)) (b - k)
        (psiComp C a b k hkb c (simplexFace τ r))).1 = _
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [psiComp, map_smul]
  have hnat_a := antiAwProd_naturality κ p (C.hpush (simplexFace τ r)) (C.hpush τ)
    (C.resW (simplexFace τ r) τ (range_simplexFace_subset τ r))
    (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r))
    (C.res_comm (simplexFace τ r) τ (range_simplexFace_subset τ r))
    b k (fun i ↦ C.FW (simplexFace τ r) ⟨i.1, by omega⟩)
    (fun i ↦ C.FW τ (r.succAbove ⟨i.1, by omega⟩))
    (fun i x ↦ C.FW_nat (simplexFace τ r) τ (range_simplexFace_subset τ r) ⟨i.1, by omega⟩
      (r.succAbove ⟨i.1, by omega⟩) rfl x)
    (mapExteriorGraded (frobTwistMap κ p
      (C.res (simplexBack (a := a) (k := k) (simplexFace τ r)) (simplexFace τ r)
        (range_simplexBack_subset _))) b
      (c (simplexBack (a := a) (k := k) (simplexFace τ r))))
  have hcomp_b := mapExteriorGraded_frobTwist_res_comp C
    (simplexBack (a := a) (k := k) (simplexFace τ r)) (simplexFace τ r) τ
    (range_simplexBack_subset (simplexFace τ r)) (range_simplexFace_subset τ r) b
    (c (simplexBack (a := a) (k := k) (simplexFace τ r)))
  have hcoc_r := C.cocycle_nat (simplexFace τ r) τ (range_simplexFace_subset τ r)
    ⟨k, by omega⟩ 0 (r.succAbove ⟨k, by omega⟩) (r.succAbove 0) rfl rfl
  have hcoc_mul : (C.cocycle τ (r.succAbove 0) 0 : C.B τ) *
      (C.cocycle τ (r.succAbove ⟨k, by omega⟩) (r.succAbove 0) : C.B τ) =
      (C.cocycle τ (r.succAbove ⟨k, by omega⟩) 0 : C.B τ) := by
    rw [mul_comm, ← Units.val_mul, C.cocycle_mul]
  simp only [Submodule.coe_smul_of_tower, frobTwist_smul_exteriorPower,
    coe_mapExteriorGraded_apply]
  rw [mapExterior_smul, map_pow, hcoc_r, ← coe_mapExteriorGraded_apply, hnat_a, hcomp_b]
  rw [← algebraMap_smul (C.B τ) ((-1 : κ) ^ (r : ℕ)),
    ← algebraMap_smul (C.B τ) ((-1 : κ) ^ (a * k)),
    ← algebraMap_smul (C.B τ) ((-1 : κ) ^ ((r : ℕ) + a * k)),
    smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [pow_add, map_mul, ← hcoc_mul, mul_pow]
  ring

private lemma psiComp_psi_dhK_inner (C : W2Cover κ p d m) (a b k : ℕ)
    (c : (K C).X a b) (τ : Fin (a + k + 2) → Fin m) (j : Fin (a + 2)) :
    let σ_back1 : Fin (a + 2) → Fin m := fun i ↦ τ ⟨k + i.1, by omega⟩
    let hback1_sub : Set.range σ_back1 ⊆ Set.range τ := by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨k + i.1, by omega⟩, rfl⟩
    mapExteriorGraded (frobTwistMap κ p (C.res σ_back1 τ hback1_sub)) b
      ((-1 : κ) ^ (j : ℕ) •
        ((⟨(C.cocycle σ_back1 (j.succAbove 0) 0 : C.B σ_back1)⟩ :
          FrobTwist κ p (C.B σ_back1)) •
          mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexFace σ_back1 j) σ_back1 (range_simplexFace_subset _ j))) b
            (c (simplexFace σ_back1 j)))) =
      (-1 : κ) ^ (j : ℕ) •
        ((⟨(C.cocycle τ ⟨k + (j.succAbove 0 : ℕ), by omega⟩ ⟨k, by omega⟩ : C.B τ)⟩ :
          FrobTwist κ p (C.B τ)) •
          mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexFace σ_back1 j) τ
              ((range_simplexFace_subset σ_back1 j).trans hback1_sub))) b
            (c (simplexFace σ_back1 j))) := by
  intro σ_back1 hback1_sub
  rw [map_smul]; congr 1
  have hnat := C.cocycle_nat σ_back1 τ hback1_sub
    (j.succAbove 0) 0 ⟨k + (j.succAbove 0 : ℕ), by omega⟩ ⟨k, by omega⟩ rfl (by simp [σ_back1])
  have hcomp := mapExteriorGraded_frobTwist_res_comp C
    (simplexFace σ_back1 j) σ_back1 τ (range_simplexFace_subset σ_back1 j) hback1_sub b
    (c (simplexFace σ_back1 j))
  apply Subtype.ext
  rw [coe_mapExteriorGraded_apply, Submodule.coe_smul, mapExterior_smul]
  have hf : frobTwistMap κ p (C.res σ_back1 τ hback1_sub)
      ⟨(C.cocycle σ_back1 (j.succAbove 0) 0 : _)⟩ =
      ⟨(C.cocycle τ ⟨k + (j.succAbove 0 : ℕ), by omega⟩ ⟨k, by omega⟩ : C.B τ)⟩ :=
    FrobTwist.ext hnat
  rw [hf, Submodule.coe_smul]; congr 1; exact congrArg Subtype.val hcomp

private lemma psiComp_psi_dhK_term (C : W2Cover κ p d m) (a b k : ℕ)
    (c : (K C).X a b) (τ : Fin (a + k + 2) → Fin m) (j : Fin (a + 2)) :
    let σ_back1 : Fin (a + 2) → Fin m := fun i ↦ τ ⟨k + i.1, by omega⟩
    let hback1_sub : Set.range σ_back1 ⊆ Set.range τ := by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨k + i.1, by omega⟩, rfl⟩
    ((-1 : κ) ^ ((a + 1) * k) •
      ((⟨(C.cocycle τ ⟨k, by omega⟩ 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
          (mapExteriorGraded (frobTwistMap κ p (C.res σ_back1 τ hback1_sub)) b
            ((-1 : κ) ^ (j : ℕ) •
              ((⟨(C.cocycle σ_back1 (j.succAbove 0) 0 : C.B σ_back1)⟩ :
                FrobTwist κ p (C.B σ_back1)) •
                mapExteriorGraded (frobTwistMap κ p
                  (C.res (simplexFace σ_back1 j) σ_back1 (range_simplexFace_subset _ j))) b
                  (c (simplexFace σ_back1 j))))))).1 =
    (-1 : κ) ^ ((a + 1) * k + (j : ℕ)) •
      ((⟨(C.cocycle τ ⟨k + (j.succAbove 0 : ℕ), by omega⟩ 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
          (mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexFace σ_back1 j) τ
              ((range_simplexFace_subset σ_back1 j).trans hback1_sub))) b
            (c (simplexFace σ_back1 j)))).1 := by
  intro σ_back1 hback1_sub
  rw [psiComp_psi_dhK_inner C a b k c τ j, antiAwProd_smul_base, map_smul]
  have hcoc_mul : (C.cocycle τ ⟨k, by omega⟩ 0 : C.B τ) *
      (C.cocycle τ ⟨k + (j.succAbove 0 : ℕ), by omega⟩ ⟨k, by omega⟩ : C.B τ) =
      (C.cocycle τ ⟨k + (j.succAbove 0 : ℕ), by omega⟩ 0 : C.B τ) := by
    rw [mul_comm, ← Units.val_mul, C.cocycle_mul]
  simp only [Submodule.coe_smul_of_tower, frobTwist_smul_exteriorPower]
  rw [← algebraMap_smul (C.B τ) ((-1 : κ) ^ ((a + 1) * k)),
    ← algebraMap_smul (C.B τ) ((-1 : κ) ^ (j : ℕ)),
    ← algebraMap_smul (C.B τ) ((-1 : κ) ^ ((a + 1) * k + (j : ℕ))),
    smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; rw [pow_add, map_mul, ← hcoc_mul, mul_pow]; ring

private lemma coe_smul_smul_antiAwProd_map_sum {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra κ B₁] [Algebra κ B₂] {BW₂ : Type u} [CommRing BW₂] [Algebra (W2 κ p) BW₂]
    [Algebra.Smooth (W2 κ p) BW₂] [Algebra BW₂ B₂]
    (hpush : IsW2Lift κ p BW₂ B₂) (φ : B₁ →ₐ[κ] B₂) (b k : ℕ)
    (F : Fin (k + 1) → FrobLift κ p BW₂ B₂) (s : κ) (u : FrobTwist κ p B₂)
    {ι : Type*} (S : Finset ι)
    (f : ι → ↥(⋀[FrobTwist κ p B₁]^b Ω[FrobTwist κ p B₁⁄κ])) :
    (s • (u • antiAwProd κ p hpush b k F
      (mapExteriorGraded (frobTwistMap κ p φ) b (∑ i ∈ S, f i)))).1 =
      ∑ i ∈ S, (s • (u • antiAwProd κ p hpush b k F
        (mapExteriorGraded (frobTwistMap κ p φ) b (f i)))).1 := by
  rw [map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, Submodule.coe_sum]

private lemma K_dh_eval (C : W2Cover κ p d m) (a b : ℕ) (c : (K C).X a b)
    (σ : Fin (a + 2) → Fin m) :
    (K C).dh a b c σ =
      ∑ j : Fin (a + 2), (-1 : κ) ^ (j : ℕ) •
        (⟨(C.cocycle σ (j.succAbove 0) 0 : C.B σ)⟩ : FrobTwist κ p (C.B σ)) •
          mapExteriorGraded (frobTwistMap κ p (C.res (simplexFace σ j) σ
            (range_simplexFace_subset σ j))) b (c (simplexFace σ j)) := rfl

private lemma psiComp_psi_dhK (C : W2Cover κ p d m) (a b k : ℕ) (hkb : k ≤ b)
    (c : (K C).X a b) (τ : Fin (a + k + 2) → Fin m) :
    let σ_back1 : Fin (a + 2) → Fin m := fun i ↦ τ ⟨k + i.1, by omega⟩
    let hback1_sub : Set.range σ_back1 ⊆ Set.range τ := by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨k + i.1, by omega⟩, rfl⟩
    (((by omega : a + 1 + k = a + k + 1) ▸
      psiComp C (a + 1) b k hkb ((K C).dh a b c) : (L C).X (a + k + 1) (b - k)) τ).1 =
    ∑ j : Fin (a + 2), (-1 : κ) ^ ((a + 1) * k + (j : ℕ)) •
      ((⟨(C.cocycle τ ⟨k + (j.succAbove 0 : ℕ), by omega⟩ 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
          (mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexFace σ_back1 j) τ
              ((range_simplexFace_subset σ_back1 j).trans hback1_sub))) b
            (c (simplexFace σ_back1 j)))).1 := by
  intro σ_back1 hback1_sub
  rw [psiComp_cast_apply C (a + 1) b k hkb (by omega) rfl ((K C).dh a b c) τ, K_dh_eval,
    coe_smul_smul_antiAwProd_map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ psiComp_psi_dhK_term C a b k c τ j

private lemma psiComp_splitL (C : W2Cover κ p d m) (a b k : ℕ) (c : (K C).X a b)
    (τ : Fin (a + k + 2) → Fin m) :
    let σ_back : Fin (a + 1) → Fin m := simplexBack (a := a) (k := k + 1) τ
    let hback_sub : Set.range σ_back ⊆ Set.range τ :=
      range_simplexBack_subset (a := a) (k := k + 1) τ
    let σ_back1 : Fin (a + 2) → Fin m := fun i ↦ τ ⟨k + i.1, by omega⟩
    let hback1_sub : Set.range σ_back1 ⊆ Set.range τ := by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨k + i.1, by omega⟩, rfl⟩
    let x_back : ↥(⋀[FrobTwist κ p (C.B τ)]^b Ω[FrobTwist κ p (C.B τ)⁄κ]) :=
      mapExteriorGraded (frobTwistMap κ p (C.res σ_back τ hback_sub)) b (c σ_back)
    let F_front : Fin (k + 2) → FrobLift κ p (C.BW τ) (C.B τ) := fun i ↦ C.FW τ ⟨i.1, by omega⟩
    let u_k1 : FrobTwist κ p (C.B τ) := ⟨(C.cocycle τ ⟨k + 1, by omega⟩ 0 : C.B τ)⟩
    (∑ r : Fin (a + k + 2), (-1 : κ) ^ ((r : ℕ) + a * k) •
      ((⟨(C.cocycle τ (r.succAbove ⟨k, by omega⟩) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k
          (fun i ↦ C.FW τ (r.succAbove ⟨i.1, by omega⟩))
          (mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexBack (a := a) (k := k) (simplexFace τ r)) τ
              ((range_simplexBack_subset (simplexFace τ r)).trans
                (range_simplexFace_subset τ r)))) b
            (c (simplexBack (a := a) (k := k) (simplexFace τ r))))).1) =
    (∑ r : Fin (k + 1), (-1 : κ) ^ ((r : ℕ) + a * k) •
      (u_k1 • antiAwProd κ p (C.hpush τ) b k
        (F_front ∘ (Fin.castSucc r).succAbove) x_back).1) +
    (∑ j : Fin (a + 1), (-1 : κ) ^ ((a + 1) * k + (j.succ : ℕ)) •
      ((⟨(C.cocycle τ ⟨k + (j.succ.succAbove 0 : ℕ), by omega⟩ 0 : C.B τ)⟩ :
        FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
          (mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexFace σ_back1 j.succ) τ
              ((range_simplexFace_subset σ_back1 j.succ).trans hback1_sub))) b
            (c (simplexFace σ_back1 j.succ)))).1) := by
  intro σ_back hback_sub σ_back1 hback1_sub x_back F_front u_k1
  let eFin : Fin (a + k + 2) ≃ Fin (k + 1) ⊕ Fin (a + 1) :=
    (finCongr (by omega : a + k + 2 = (k + 1) + (a + 1))).trans finSumFinEquiv.symm
  rw [← Equiv.sum_comp eFin.symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_val : (eFin.symm (Sum.inl r) : ℕ) = r.1 := by simp [eFin]
    have hvk : (eFin.symm (Sum.inl r)).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext
      have hle : eFin.symm (Sum.inl r) ≤ (⟨k, by omega⟩ : Fin (a + k + 1)).castSucc :=
        Fin.le_def.mpr (by simp only [hr_val, Fin.val_castSucc]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have hback_eq :
        simplexBack (a := a) (k := k) (simplexFace τ (eFin.symm (Sum.inl r))) = σ_back := by
      funext i
      change τ ((eFin.symm (Sum.inl r)).succAbove ⟨k + i.1, by omega⟩) = τ ⟨k + 1 + i.1, by omega⟩
      congr 1; ext
      have hle : eFin.symm (Sum.inl r) ≤ (⟨k + i.1, by omega⟩ : Fin (a + k + 1)).castSucc :=
        Fin.le_def.mpr (by simp only [hr_val, Fin.val_castSucc]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      simp only [Fin.val_succ]; omega
    have hF_eq :
        (fun i : Fin (k + 1) ↦ C.FW τ ((eFin.symm (Sum.inl r)).succAbove ⟨i.1, by omega⟩)) =
        F_front ∘ (Fin.castSucc r).succAbove := by
      funext i
      change C.FW τ ((eFin.symm (Sum.inl r)).succAbove ⟨i.1, by omega⟩) =
        C.FW τ ⟨((Fin.castSucc r).succAbove i).1, by omega⟩
      congr 1; ext
      dsimp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hr_val] at * <;> omega
    have harg : mapExteriorGraded (frobTwistMap κ p
        (C.res (simplexBack (a := a) (k := k) (simplexFace τ (eFin.symm (Sum.inl r)))) τ
          ((range_simplexBack_subset _).trans (range_simplexFace_subset τ _)))) b
        (c (simplexBack (a := a) (k := k) (simplexFace τ (eFin.symm (Sum.inl r))))) = x_back := by
      generalize (range_simplexBack_subset (simplexFace τ (eFin.symm (Sum.inl r)))).trans
        (range_simplexFace_subset τ (eFin.symm (Sum.inl r))) = hsub'
      revert hsub'; rw [hback_eq]; intro _; rfl
    have hcoc : (⟨(C.cocycle τ ((eFin.symm (Sum.inl r)).succAbove ⟨k, by omega⟩) 0 : C.B τ)⟩ :
        FrobTwist κ p (C.B τ)) = u_k1 := by rw [hvk]
    have hprod := congrArg₂ (fun F x ↦ antiAwProd κ p (C.hpush τ) b k F x) hF_eq harg
    exact congrArg₂ (· • ·) (by rw [hr_val]) (congrArg Subtype.val (congrArg₂ (· • ·) hcoc hprod))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_val : (eFin.symm (Sum.inr j) : ℕ) = k + 1 + j.1 := by simp [eFin]
    have hvk : (eFin.symm (Sum.inr j)).succAbove ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
      ext
      have hlt : (⟨k, by omega⟩ : Fin (a + k + 1)).castSucc < eFin.symm (Sum.inr j) :=
        Fin.lt_def.mpr (by simp only [Fin.val_castSucc, hj_val]; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    have hj0 : (j.succ.succAbove 0 : ℕ) = 0 := by
      rw [Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)]; rfl
    have hvk' : (⟨k + (j.succ.succAbove 0 : ℕ), by omega⟩ : Fin (a + k + 2)) =
        ⟨k, by omega⟩ := by ext; exact (congrArg (k + ·) hj0).trans (add_zero k)
    have hback_eq : simplexBack (a := a) (k := k) (simplexFace τ (eFin.symm (Sum.inr j))) =
        simplexFace σ_back1 j.succ := by
      funext i
      change τ ((eFin.symm (Sum.inr j)).succAbove ⟨k + i.1, by omega⟩) =
        τ ⟨k + (j.succ.succAbove i).1, by omega⟩
      congr 1; ext
      dsimp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hj_val] at * <;> omega
    have hF_eq :
        (fun i : Fin (k + 1) ↦ C.FW τ ((eFin.symm (Sum.inr j)).succAbove ⟨i.1, by omega⟩)) =
        fun i ↦ C.FW τ ⟨i.1, by omega⟩ := by
      funext i; congr 1; ext
      have hlt : (⟨i.1, by omega⟩ : Fin (a + k + 1)).castSucc < eFin.symm (Sum.inr j) :=
        Fin.lt_def.mpr (by simp only [Fin.val_castSucc, hj_val]; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    have hexp : (eFin.symm (Sum.inr j) : ℕ) + a * k = (a + 1) * k + (j.succ : ℕ) := by
      rw [hj_val, Fin.val_succ]; ring
    have harg : mapExteriorGraded (frobTwistMap κ p
        (C.res (simplexBack (a := a) (k := k) (simplexFace τ (eFin.symm (Sum.inr j)))) τ
          ((range_simplexBack_subset _).trans (range_simplexFace_subset τ _)))) b
        (c (simplexBack (a := a) (k := k) (simplexFace τ (eFin.symm (Sum.inr j))))) =
        mapExteriorGraded (frobTwistMap κ p
          (C.res (simplexFace σ_back1 j.succ) τ
            ((range_simplexFace_subset σ_back1 j.succ).trans hback1_sub))) b
          (c (simplexFace σ_back1 j.succ)) := by
      generalize (range_simplexBack_subset (simplexFace τ (eFin.symm (Sum.inr j)))).trans
        (range_simplexFace_subset τ (eFin.symm (Sum.inr j))) = hsub'
      revert hsub'; rw [hback_eq]; intro _; rfl
    have hcoc : (⟨(C.cocycle τ ((eFin.symm (Sum.inr j)).succAbove ⟨k, by omega⟩) 0 : C.B τ)⟩ :
        FrobTwist κ p (C.B τ)) =
        ⟨(C.cocycle τ ⟨k + (j.succ.succAbove 0 : ℕ), by omega⟩ 0 : C.B τ)⟩ := by
      rw [hvk, hvk']
    have hprod := congrArg₂ (fun F x ↦ antiAwProd κ p (C.hpush τ) b k F x) hF_eq harg
    exact congrArg₂ (· • ·) (by rw [hexp]) (congrArg Subtype.val (congrArg₂ (· • ·) hcoc hprod))

private lemma psiComp_chain_head0 (C : W2Cover κ p d m) (a b k : ℕ) (c : (K C).X a b)
    (τ : Fin (a + k + 2) → Fin m) :
    let σ_back : Fin (a + 1) → Fin m := simplexBack (a := a) (k := k + 1) τ
    let hback_sub : Set.range σ_back ⊆ Set.range τ :=
      range_simplexBack_subset (a := a) (k := k + 1) τ
    let σ_back1 : Fin (a + 2) → Fin m := fun i ↦ τ ⟨k + i.1, by omega⟩
    let hback1_sub : Set.range σ_back1 ⊆ Set.range τ := by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨k + i.1, by omega⟩, rfl⟩
    let x_back : ↥(⋀[FrobTwist κ p (C.B τ)]^b Ω[FrobTwist κ p (C.B τ)⁄κ]) :=
      mapExteriorGraded (frobTwistMap κ p (C.res σ_back τ hback_sub)) b (c σ_back)
    let F_front : Fin (k + 2) → FrobLift κ p (C.BW τ) (C.B τ) := fun i ↦ C.FW τ ⟨i.1, by omega⟩
    let u_k1 : FrobTwist κ p (C.B τ) := ⟨(C.cocycle τ ⟨k + 1, by omega⟩ 0 : C.B τ)⟩
    ((-1 : κ) ^ ((a + 1) * k + (0 : Fin (a + 2))) •
      ((⟨(C.cocycle τ ⟨k + ((0 : Fin (a + 2)).succAbove 0 : ℕ), by omega⟩ 0 : C.B τ)⟩ :
        FrobTwist κ p (C.B τ)) •
        antiAwProd κ p (C.hpush τ) b k (fun i ↦ C.FW τ ⟨i.1, by omega⟩)
          (mapExteriorGraded (frobTwistMap κ p
            (C.res (simplexFace σ_back1 0) τ
              ((range_simplexFace_subset σ_back1 0).trans hback1_sub))) b
            (c (simplexFace σ_back1 0)))).1) =
    -((-1 : κ) ^ ((k + 1) + a * k) •
      (u_k1 • antiAwProd κ p (C.hpush τ) b k
        (F_front ∘ (Fin.last (k + 1)).succAbove) x_back).1) := by
  intro σ_back hback_sub σ_back1 hback1_sub x_back F_front u_k1
  have hback0 : simplexFace σ_back1 0 = σ_back := by
    funext i; change τ ⟨k + (i.succ : ℕ), by omega⟩ = τ ⟨k + 1 + i.1, by omega⟩
    congr 1; ext; simp; omega
  have hF_last : (fun i : Fin (k + 1) ↦ C.FW τ ⟨i.1, by omega⟩) =
      F_front ∘ (Fin.last (k + 1)).succAbove := by
    funext i; change C.FW τ ⟨i.1, by omega⟩ = C.FW τ ⟨((Fin.last (k + 1)).succAbove i).1, by omega⟩
    congr 1; ext; simp [Fin.succAbove_last]
  have hsign : (-1 : κ) ^ ((a + 1) * k + (0 : Fin (a + 2))) = -((-1 : κ) ^ ((k + 1) + a * k)) := by
    have hexp : (k + 1) + a * k = (a + 1) * k + 1 := by ring
    change (-1 : κ) ^ ((a + 1) * k + 0) = -((-1 : κ) ^ ((k + 1) + a * k))
    rw [add_zero, hexp, pow_succ, mul_neg, mul_one, neg_neg]
  have hidx : (⟨k + ((0 : Fin (a + 2)).succAbove 0 : ℕ), by omega⟩ : Fin (a + k + 2)) =
      ⟨k + 1, by omega⟩ := by ext; simp
  have harg : mapExteriorGraded (frobTwistMap κ p
      (C.res (simplexFace σ_back1 0) τ ((range_simplexFace_subset σ_back1 0).trans hback1_sub))) b
      (c (simplexFace σ_back1 0)) = x_back := by
    generalize (range_simplexFace_subset σ_back1 0).trans hback1_sub = hsub'
    revert hsub'; rw [hback0]; intro _; rfl
  have hcoc : (⟨(C.cocycle τ ⟨k + ((0 : Fin (a + 2)).succAbove 0 : ℕ), by omega⟩ 0 : C.B τ)⟩ :
      FrobTwist κ p (C.B τ)) = u_k1 := by rw [hidx]
  have hprod := congrArg₂ (fun F x ↦ antiAwProd κ p (C.hpush τ) b k F x) hF_last harg
  rw [hsign, neg_smul]
  exact congrArg (fun z ↦ -((-1 : κ) ^ ((k + 1) + a * k) • z.1)) (congrArg₂ (· • ·) hcoc hprod)

private lemma psiComp_chain_cech (C : W2Cover κ p d m) (a b k : ℕ)
    (τ : Fin (a + k + 2) → Fin m)
    (x_back : ↥(⋀[FrobTwist κ p (C.B τ)]^b Ω[FrobTwist κ p (C.B τ)⁄κ]))
    (F_front : Fin (k + 2) → FrobLift κ p (C.BW τ) (C.B τ)) (u_k1 : FrobTwist κ p (C.B τ)) :
    (∑ r : Fin (k + 1), (-1 : κ) ^ ((r : ℕ) + a * k) •
      (u_k1 • antiAwProd κ p (C.hpush τ) b k
        (F_front ∘ (Fin.castSucc r).succAbove) x_back).1) -
    -((-1 : κ) ^ ((k + 1) + a * k) •
      (u_k1 • antiAwProd κ p (C.hpush τ) b k
        (F_front ∘ (Fin.last (k + 1)).succAbove) x_back).1) =
    (-1 : κ) ^ (a * k) • (u_k1.val ^ p •
      ∑ r : Fin (k + 2), (-1 : C.B τ) ^ (r : ℕ) •
        (antiAwProd κ p (C.hpush τ) b k (F_front ∘ r.succAbove) x_back).1) := by
  rw [sub_neg_eq_add, Finset.smul_sum, Finset.smul_sum]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have hterm : ∀ r : Fin (k + 2),
      (-1 : κ) ^ ((r : ℕ) + a * k) •
        (u_k1 • antiAwProd κ p (C.hpush τ) b k (F_front ∘ r.succAbove) x_back).1 =
      (-1 : κ) ^ (a * k) • (u_k1.val ^ p • ((-1 : C.B τ) ^ (r : ℕ) •
        (antiAwProd κ p (C.hpush τ) b k (F_front ∘ r.succAbove) x_back).1)) := fun r ↦ by
    rw [frobTwist_smul_exteriorPower, Submodule.coe_smul, add_comm (r : ℕ), pow_add, mul_smul,
      ← algebraMap_smul (C.B τ) ((-1 : κ) ^ (r : ℕ)), map_pow, map_neg, map_one,
      smul_comm ((-1 : C.B τ) ^ (r : ℕ)) (u_k1.val ^ p)]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun (r : Fin (k + 1)) _ ↦ hterm r.castSucc)
    (hterm (Fin.last _))

omit [Fact p.Prime] [PerfectRing κ p] in
private lemma smul_deRhamDiff_sign_swap {B : Type u} [CommRing B] [Algebra κ B]
    (a k : ℕ) (u : FrobTwist κ p B) (x : ExteriorAlgebra B Ω[B⁄κ]) :
    (-1 : κ) ^ (a + k + 1) • deRhamDiff κ B ((-1 : κ) ^ (a * (k + 1)) • (u.val ^ p • x)) =
    (-1 : κ) ^ (a * k) • (u.val ^ p • ((-1 : B) ^ (k + 1) • deRhamDiff κ B x)) := by
  rw [map_smul, deRhamDiff_smul_pow_prime κ p, smul_smul, ← pow_add]
  have hexp : a + k + 1 + a * (k + 1) = a * k + (k + 1) + 2 * a := by ring
  rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_add, mul_smul]
  congr 1
  rw [← algebraMap_smul B ((-1 : κ) ^ (k + 1)), map_pow, map_neg, map_one,
    smul_comm ((-1 : B) ^ (k + 1)) (u.val ^ p)]

private lemma psiComp_chain_dR (C : W2Cover κ p d m) (a b k : ℕ) (c : (K C).X a b)
    (τ : Fin (a + k + 2) → Fin m) :
    let σ_back : Fin (a + 1) → Fin m := simplexBack (a := a) (k := k + 1) τ
    let hback_sub : Set.range σ_back ⊆ Set.range τ :=
      range_simplexBack_subset (a := a) (k := k + 1) τ
    let x_back : ↥(⋀[FrobTwist κ p (C.B τ)]^b Ω[FrobTwist κ p (C.B τ)⁄κ]) :=
      mapExteriorGraded (frobTwistMap κ p (C.res σ_back τ hback_sub)) b (c σ_back)
    let F_front : Fin (k + 2) → FrobLift κ p (C.BW τ) (C.B τ) := fun i ↦ C.FW τ ⟨i.1, by omega⟩
    let u_k1 : FrobTwist κ p (C.B τ) := ⟨(C.cocycle τ ⟨k + 1, by omega⟩ 0 : C.B τ)⟩
    (-1 : κ) ^ (a + k + 1) •
      (if hk1 : k + 1 ≤ b then
        deRhamDiff κ (C.B τ)
          (((by omega : a + (k + 1) = a + k + 1) ▸ (by omega : b - (k + 1) = b - k - 1) ▸
            psiComp C a b (k + 1) hk1 c : (L C).X (a + k + 1) (b - k - 1)) τ).1
      else 0) =
    (-1 : κ) ^ (a * k) • (u_k1.val ^ p •
      ((-1 : C.B τ) ^ (k + 1) •
        deRhamDiff κ (C.B τ) (antiAwProd κ p (C.hpush τ) b (k + 1) F_front x_back).1)) := by
  intro σ_back hback_sub x_back F_front u_k1
  split_ifs with hk1
  · rw [psiComp_cast_apply C a b (k + 1) hk1 (by omega : a + (k + 1) = a + k + 1)
      (by omega : b - (k + 1) = b - k - 1) c τ,
      Submodule.coe_smul_of_tower, frobTwist_smul_exteriorPower]
    exact smul_deRhamDiff_sign_swap a k u_k1 _
  · rw [antiAwProd_eq_zero_of_lt κ p (C.hpush τ) (by omega) F_front x_back]; simp

/-- Key chain-map identity on each component `(a, b)` and shift `k`:
`dh_L (psiComp a b k c) - psiComp (a + 1) b k (dh_K c) +`
`(-1)^(a + k + 1) dv_L (psiComp a b (k + 1) c) = 0`. -/
private lemma psiComp_chain_identity (C : W2Cover κ p d m) (a b k p0 q0 : ℕ) (hkb : k ≤ b)
    (hp0 : a + k = p0) (hq0 : b - k = q0) (c : (K C).X a b) (τ : Fin (p0 + 2) → Fin m) :
    ((L C).dh p0 q0 (hp0 ▸ hq0 ▸ psiComp C a b k hkb c) τ).1 -
      (((by omega : a + 1 + k = p0 + 1) ▸ hq0 ▸
        psiComp C (a + 1) b k hkb ((K C).dh a b c) : (L C).X (p0 + 1) q0) τ).1 +
      (-1 : κ) ^ (p0 + 1) •
        (if hk1 : k + 1 ≤ b then
          deRhamDiff κ (C.B τ)
            (((by omega : a + (k + 1) = p0 + 1) ▸ (by omega : b - (k + 1) = q0 - 1) ▸
              psiComp C a b (k + 1) hk1 c : (L C).X (p0 + 1) (q0 - 1)) τ).1
        else 0) = 0 := by
  subst hp0; subst hq0
  let σ_back : Fin (a + 1) → Fin m := simplexBack (a := a) (k := k + 1) τ
  have hback_sub : Set.range σ_back ⊆ Set.range τ :=
    range_simplexBack_subset (a := a) (k := k + 1) τ
  let x_back : ↥(⋀[FrobTwist κ p (C.B τ)]^b Ω[FrobTwist κ p (C.B τ)⁄κ]) :=
    mapExteriorGraded (frobTwistMap κ p (C.res σ_back τ hback_sub)) b (c σ_back)
  let F_front : Fin (k + 2) → FrobLift κ p (C.BW τ) (C.B τ) := fun i ↦ C.FW τ ⟨i.1, by omega⟩
  let u_k1 : FrobTwist κ p (C.B τ) := ⟨(C.cocycle τ ⟨k + 1, by omega⟩ 0 : C.B τ)⟩
  have hpsiK := (psiComp_psi_dhK C a b k hkb c τ).trans (Fin.sum_univ_succ _)
  rw [psiComp_dhL C a b k hkb c τ, psiComp_splitL C a b k c τ, hpsiK,
    psiComp_chain_head0 C a b k c τ]
  have hcancel : ∀ (X Y Z W : ExteriorAlgebra (C.B τ) Ω[C.B τ⁄κ]),
      X + Y - (Z + Y) + W = (X - Z) + W := fun _ _ _ _ ↦ by abel
  rw [hcancel, psiComp_chain_cech C a b k τ x_back F_front u_k1,
    psiComp_chain_dR C a b k c τ, ← smul_add, ← smul_add,
    cechDiff_antiAwProd_add_deRhamDiff κ p (C.hpush τ) b k F_front x_back, smul_zero, smul_zero]

private noncomputable def psiTerm (C : W2Cover κ p d m) {n p' q' : ℕ} (h : p' + q' = n)
    (x : (K C).total.X n) (a : ℕ) : (L C).X p' q' :=
  if ha : a ≤ p' then
    (by omega : a + (p' - a) = p') ▸
      (by omega : (n - a) - (p' - a) = q') ▸
      psiComp C a (n - a) (p' - a) (by omega) (x a (n - a) ⟨by omega⟩)
  else 0

private lemma psiTerm_of_le (C : W2Cover κ p d m) {n p' q' : ℕ} (h : p' + q' = n)
    (x : (K C).total.X n) {a : ℕ} (ha : a ≤ p') :
    psiTerm C h x a =
      (by omega : a + (p' - a) = p') ▸
        (by omega : (n - a) - (p' - a) = q') ▸
        psiComp C a (n - a) (p' - a) (by omega) (x a (n - a) ⟨by omega⟩) := by
  simp only [psiTerm, ha, ↓reduceDIte]

private lemma cast_psiComp_add (C : W2Cover κ p d m) {a b k p' q' : ℕ} (hkb : k ≤ b)
    (h1 : a + k = p') (h2 : b - k = q') (x y : (K C).X a b) :
    (h1 ▸ h2 ▸ psiComp C a b k hkb (x + y) : (L C).X p' q') =
      (h1 ▸ h2 ▸ psiComp C a b k hkb x) + (h1 ▸ h2 ▸ psiComp C a b k hkb y) := by
  subst h1; subst h2; exact psiComp_add C a b k hkb x y

private lemma cast_psiComp_smul (C : W2Cover κ p d m) {a b k p' q' : ℕ} (hkb : k ≤ b)
    (h1 : a + k = p') (h2 : b - k = q') (s : κ) (x : (K C).X a b) :
    (h1 ▸ h2 ▸ psiComp C a b k hkb (s • x) : (L C).X p' q') =
      s • (h1 ▸ h2 ▸ psiComp C a b k hkb x) := by
  subst h1; subst h2; exact psiComp_smul C a b k hkb s x

private lemma cast_psiComp_zero (C : W2Cover κ p d m) {a b k p' q' : ℕ} (hkb : k ≤ b)
    (h1 : a + k = p') (h2 : b - k = q') :
    (h1 ▸ h2 ▸ psiComp C a b k hkb 0 : (L C).X p' q') = 0 := by
  subst h1; subst h2; exact psiComp_zero C a b k hkb

private lemma psiTerm_add (C : W2Cover κ p d m) {n p' q' : ℕ} (h : p' + q' = n)
    (x y : (K C).total.X n) (a : ℕ) :
    psiTerm C h (x + y) a = psiTerm C h x a + psiTerm C h y a := by
  by_cases ha : a ≤ p'
  · simp only [psiTerm, ha, ↓reduceDIte]
    exact cast_psiComp_add C (by omega) (by omega) (by omega) _ _
  · simp [psiTerm, ha]

private lemma psiTerm_smul (C : W2Cover κ p d m) {n p' q' : ℕ} (h : p' + q' = n)
    (s : κ) (x : (K C).total.X n) (a : ℕ) :
    psiTerm C h (s • x) a = s • psiTerm C h x a := by
  by_cases ha : a ≤ p'
  · simp only [psiTerm, ha, ↓reduceDIte]
    exact cast_psiComp_smul C (by omega) (by omega) (by omega) s _
  · simp [psiTerm, ha]

private lemma psiTerm_eq_zero_of_x_eq_zero (C : W2Cover κ p d m) {n p' q' : ℕ}
    (h : p' + q' = n) (x : (K C).total.X n) {a : ℕ} (ha : a ≤ p')
    (hx0 : x a (n - a) ⟨by omega⟩ = 0) : psiTerm C h x a = 0 := by
  simp only [psiTerm, ha, ↓reduceDIte, hx0]
  exact cast_psiComp_zero C (by omega) (by omega) (by omega)

private noncomputable def deligneFilteredTotalHom_f (C : W2Cover κ p d m) (n : ℕ) :
    (K C).total.X n ⟶ (L C).total.X n :=
  ModuleCat.ofHom
    { toFun := fun x p' q' h ↦ ∑ a ∈ Finset.range (p' + 1), psiTerm C h.down x a
      map_add' := fun x y ↦ by
        funext p' q' h
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ psiTerm_add C h.down x y a
      map_smul' := fun s x ↦ by
        funext p' q' h
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ psiTerm_smul C h.down s x a }

private lemma totalDFun_K_zero (C : W2Cover κ p d m) (n q : ℕ) (h : PLift (0 + q = n + 1))
    (x : (K C).total.X n) : (K C).totalDFun n x 0 q h = 0 := by
  cases q with
  | zero => have := h.down; omega
  | succ m' => rfl

private lemma totalDFun_K_succ (C : W2Cover κ p d m) (n a q : ℕ)
    (h : PLift (a + 1 + q = n + 1)) (x : (K C).total.X n) :
    (K C).totalDFun n x (a + 1) q h = (K C).dh a q (x a q ⟨by have := h.down; omega⟩) := by
  cases q with
  | zero => rfl
  | succ m' =>
    change (K C).dh a (m' + 1) (x a (m' + 1) ⟨by have := h.down; omega⟩) +
      (-1 : κ) ^ (a + 1) • (0 : (K C).X (a + 1) (m' + 1)) = _
    rw [smul_zero, add_zero]

private lemma L_sum_apply (C : W2Cover κ p d m) {a b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (L C).X a b) (τ : Fin (a + 1) → Fin m) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ :=
  Finset.sum_apply τ s f

private lemma psiComp_zero_k (C : W2Cover κ p d m) (a b : ℕ) (c : (K C).X a b)
    (σ : Fin (a + 1) → Fin m) :
    psiComp C a b 0 (Nat.zero_le b) c σ =
      antiAwProd κ p (C.hpush σ) b 0 (fun _ ↦ C.FW σ 0) (c σ) := by
  simp only [psiComp, mul_zero, pow_zero, one_smul]
  have hcoc : C.cocycle σ ⟨0, by omega⟩ 0 = 1 := C.cocycle_self σ 0
  have hback_id : simplexBack (a := a) (k := 0) σ = σ := by funext i; simp [simplexBack]
  have h1_smul : (⟨(C.cocycle σ ⟨0, by omega⟩ 0 : C.B σ)⟩ : FrobTwist κ p (C.B σ)) = 1 := by
    apply FrobTwist.ext; exact congrArg Units.val hcoc
  rw [h1_smul, one_smul]
  have hres_id : mapExteriorGraded (frobTwistMap κ p (C.res (simplexBack (a := a) (k := 0) σ) σ
      (range_simplexBack_subset (a := a) (k := 0) σ))) b
      (c (simplexBack (a := a) (k := 0) σ)) = c σ :=
    (mapExteriorGraded_frobTwist_res_congr C hback_id σ _ Set.Subset.rfl b c).trans
      (mapExteriorGraded_frobTwist_res_id C σ b (c σ))
  have hF0 : (fun i : Fin 1 ↦ C.FW σ ⟨i.1, by omega⟩) = fun _ ↦ C.FW σ 0 :=
    funext fun i ↦ congrArg (C.FW σ) (Fin.ext (by simp [Fin.eq_zero i]))
  rw [hres_id, hF0]

private lemma psiTerm_diag (C : W2Cover κ p d m) {n p' q' : ℕ} (h : p' + q' = n)
    (x : (K C).total.X n) (σ : Fin (p' + 1) → Fin m) :
    psiTerm C h x p' σ =
      antiAwProd κ p (C.hpush σ) q' 0 (fun _ ↦ C.FW σ 0) (x p' q' ⟨h⟩ σ) := by
  rw [psiTerm_of_le C h x (le_refl p')]
  have hq' : n - p' = q' := by omega
  have hk0 : p' - p' = 0 := Nat.sub_self p'
  generalize (by omega : p' + (p' - p') = p') = h1'
  generalize (by omega : (n - p') - (p' - p') = q') = h2'
  generalize (by omega : p' - p' ≤ n - p') = h3'
  generalize (by omega : p' + (n - p') = n) = h4'
  revert h1' h2' h3' h4'; rw [hk0, hq']; intro _ _ _ _
  exact psiComp_zero_k C p' q' (x p' q' ⟨h⟩) σ

private lemma deRhamDiff_psiTerm_diag (C : W2Cover κ p d m) {n p' q' : ℕ} (h : p' + q' = n)
    (x : (K C).total.X n) (σ : Fin (p' + 1) → Fin m) :
    deRhamDiff κ (C.B σ) (psiTerm C h x p' σ).1 = 0 := by
  rw [psiTerm_diag C h x σ]
  exact (mem_deRhamCocycle_iff).mp
    (antiAwProd_zero_mem_cocycle κ p (C.hpush σ) q' (fun _ ↦ C.FW σ 0) (x p' q' ⟨h⟩ σ))

private lemma deligneFilteredTotalHom_comm (C : W2Cover κ p d m) (n : ℕ) :
    deligneFilteredTotalHom_f C n ≫ (L C).total.d n (n + 1) =
      (K C).total.d n (n + 1) ≫ deligneFilteredTotalHom_f C (n + 1) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ funext fun p' ↦ funext fun q' ↦ funext fun h ↦ funext fun τ ↦ ?_
  have hdK : (K C).total.d n (n + 1) = (K C).totalD n := CochainComplex.of_d _ _ n
  have hdL : (L C).total.d n (n + 1) = (L C).totalD n := CochainComplex.of_d _ _ n
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    hdK, hdL, CochainBicomplex.totalD_hom_apply, CochainBicomplex.totalD_hom_apply]
  change ((L C).totalDFun n (fun p₁ q₁ h₁ ↦
      ∑ a ∈ Finset.range (p₁ + 1), psiTerm C h₁.down x a) p' q' h τ) =
    (∑ a ∈ Finset.range (p' + 1), psiTerm C h.down ((K C).totalDFun n x) a) τ
  apply Subtype.ext
  have hd := h.down
  rcases p' with _ | p0
  · rcases q' with _ | q0
    · omega
    · have hq0 : q0 = n := by omega
      subst q0
      have h0x := totalDFun_K_zero C n (n + 1 - 0) ⟨by omega⟩ x
      change (((L C).dv 0 n (∑ a ∈ Finset.range 1, psiTerm C (zero_add n) x a)) τ).1 =
        ((∑ a ∈ Finset.range 1, psiTerm C hd ((K C).totalDFun n x) a) τ).1
      rw [Finset.sum_range_one, Finset.sum_range_one,
        psiTerm_eq_zero_of_x_eq_zero C hd _ (le_refl 0) h0x]
      exact deRhamDiff_psiTerm_diag C (zero_add n) x τ
  · have hLHS_sum :
        (((L C).totalDFun n (fun p₁ q₁ h₁ ↦
          ∑ a ∈ Finset.range (p₁ + 1), psiTerm C h₁.down x a)) (p0 + 1) q' h τ).1 -
        ((∑ a ∈ Finset.range (p0 + 2),
          psiTerm C hd ((K C).totalDFun n x) a) τ).1 = 0 := by
      have hRHS :
          ((∑ a ∈ Finset.range (p0 + 2),
            psiTerm C hd ((K C).totalDFun n x) a) τ).1 =
          ∑ a : Fin (p0 + 1),
            (((by omega : a.1 + 1 + (p0 - a.1) = p0 + 1) ▸
              (by omega : (n - a.1) - (p0 - a.1) = q') ▸
              psiComp C (a.1 + 1) (n - a.1) (p0 - a.1) (by omega)
                ((K C).dh a.1 (n - a.1) (x a.1 (n - a.1) ⟨by omega⟩)) :
                (L C).X (p0 + 1) q') τ).1 := by
        rw [L_sum_apply C, Submodule.coe_sum, Finset.sum_range_succ']
        have h0x := totalDFun_K_zero C n (n + 1 - 0) ⟨by omega⟩ x
        have h0L : ((0 : (L C).X (p0 + 1) q') τ).1 = 0 := rfl
        rw [psiTerm_eq_zero_of_x_eq_zero C hd _ (Nat.zero_le _) h0x,
          h0L, add_zero, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [psiTerm_of_le C hd _ (by omega : a.1 + 1 ≤ p0 + 1)]
        have hsub1 : n + 1 - (a.1 + 1) = n - a.1 := by omega
        have hsub2 : p0 + 1 - (a.1 + 1) = p0 - a.1 := by omega
        have htot := totalDFun_K_succ C n a.1 (n - a.1) ⟨by omega⟩ x
        generalize (by omega : p0 + 1 - (a.1 + 1) ≤ n + 1 - (a.1 + 1)) = h1'
        generalize (by omega : a.1 + 1 + (p0 + 1 - (a.1 + 1)) = p0 + 1) = h2'
        generalize (by omega : (n + 1 - (a.1 + 1)) - (p0 + 1 - (a.1 + 1)) = q') = h3'
        generalize (by omega : a.1 + 1 + (n + 1 - (a.1 + 1)) = n + 1) = h4'
        revert h1' h2' h3' h4'; rw [hsub1, hsub2]; intro _ _ _ _; rw [htot]
      rw [hRHS]
      rcases q' with _ | q0
      · change (((L C).dh p0 0 (∑ a ∈ Finset.range (p0 + 1),
            psiTerm C (by omega : p0 + 0 = n) x a)) τ).1 - _ = 0
        rw [map_sum, L_sum_apply C, Submodule.coe_sum, ← Fin.sum_univ_eq_sum_range,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [psiTerm_of_le C (by omega : p0 + 0 = n) x (by omega : a.1 ≤ p0)]
        have hid := psiComp_chain_identity C a.1 (n - a.1) (p0 - a.1) p0 0 (by omega)
          (by omega) (by omega) (x a.1 (n - a.1) ⟨by omega⟩) τ
        have hnot : ¬(p0 - a.1 + 1 ≤ n - a.1) := by omega
        simp only [hnot, ↓reduceDIte, smul_zero, add_zero] at hid
        exact hid
      · change (((L C).dh p0 (q0 + 1) (∑ a ∈ Finset.range (p0 + 1),
            psiTerm C (by omega : p0 + (q0 + 1) = n) x a)) τ).1 +
          (-1 : κ) ^ (p0 + 1) • (((L C).dv (p0 + 1) q0 (∑ a ∈ Finset.range (p0 + 2),
            psiTerm C (by omega : p0 + 1 + q0 = n) x a)) τ).1 - _ = 0
        have hdv_split :
            (((L C).dv (p0 + 1) q0 (∑ a ∈ Finset.range (p0 + 2),
              psiTerm C (by omega : p0 + 1 + q0 = n) x a)) τ).1 =
            ∑ a : Fin (p0 + 1),
              deRhamDiff κ (C.B τ)
                (((by omega : a.1 + (p0 - a.1 + 1) = p0 + 1) ▸
                  (by omega : (n - a.1) - (p0 - a.1 + 1) = q0) ▸
                  psiComp C a.1 (n - a.1) (p0 - a.1 + 1) (by omega)
                    (x a.1 (n - a.1) ⟨by omega⟩) : (L C).X (p0 + 1) q0) τ).1 := by
          change deRhamDiff κ (C.B τ) ((∑ a ∈ Finset.range (p0 + 2),
            psiTerm C (by omega : p0 + 1 + q0 = n) x a) τ).1 = _
          rw [L_sum_apply C, Submodule.coe_sum, map_sum, Finset.sum_range_succ,
            deRhamDiff_psiTerm_diag C (by omega : p0 + 1 + q0 = n) x τ, add_zero,
            ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [psiTerm_of_le C _ x (by omega : a.1 ≤ p0 + 1)]
          have hk : p0 + 1 - a.1 = p0 - a.1 + 1 := by omega
          generalize (by omega : p0 + 1 - a.1 ≤ n - a.1) = h1'
          generalize (by omega : a.1 + (p0 + 1 - a.1) = p0 + 1) = h2'
          generalize (by omega : (n - a.1) - (p0 + 1 - a.1) = q0) = h3'
          revert h1' h2' h3'; rw [hk]; intro _ _ _; rfl
        rw [hdv_split, map_sum, L_sum_apply C, Submodule.coe_sum, ← Fin.sum_univ_eq_sum_range,
          Finset.smul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [psiTerm_of_le C (by omega : p0 + (q0 + 1) = n) x (by omega : a.1 ≤ p0)]
        have hid := psiComp_chain_identity C a.1 (n - a.1) (p0 - a.1) p0 (q0 + 1) (by omega)
          (by omega) (by omega) (x a.1 (n - a.1) ⟨by omega⟩) τ
        have hyes : p0 - a.1 + 1 ≤ n - a.1 := by omega
        simp only [hyes, ↓reduceDIte] at hid
        exact hid
    exact sub_eq_zero.mp hLHS_sum

private noncomputable def deligneFilteredTotalHom_diag_f (C : W2Cover κ p d m) (a b : ℕ) :
    ((K C).col a).X b ⟶ ((L C).col a).X b :=
  ModuleCat.ofHom
    { toFun := fun c σ ↦ antiAwProd κ p (C.hpush σ) b 0 (fun _ ↦ C.FW σ 0) (c σ)
      map_add' := fun c₁ c₂ ↦ by funext σ; exact map_add _ _ _
      map_smul' := fun s c ↦ by
        funext σ; exact antiAwProd_smul_base C σ b 0 (fun _ ↦ C.FW σ 0) s (c σ) }

private noncomputable def deligneFilteredTotalHom_diag (C : W2Cover κ p d m) (a : ℕ) :
    (K C).col a ⟶ (L C).col a :=
  CochainComplex.ofHom (deligneFilteredTotalHom_diag_f C a) fun b ↦ by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ funext fun σ ↦ ?_
    have hdK : ((K C).col a).d b (b + 1) = 0 := CochainComplex.of_d _ _ b
    have hdL : ((L C).col a).d b (b + 1) = (L C).dv a b := CochainComplex.of_d _ _ b
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      hdK, hdL, ModuleCat.hom_zero, LinearMap.zero_apply]
    change deRhamGradedDiff κ (C.B σ) b
        (antiAwProd κ p (C.hpush σ) b 0 (fun _ ↦ C.FW σ 0) (c σ)) =
      antiAwProd κ p (C.hpush σ) (b + 1) 0 (fun _ ↦ C.FW σ 0) 0
    rw [map_zero]
    exact Subtype.ext ((mem_deRhamCocycle_iff).mp
      (antiAwProd_zero_mem_cocycle κ p (C.hpush σ) b (fun _ ↦ C.FW σ 0) (c σ)))

private lemma deligneFilteredTotalHom_hdiag (C : W2Cover κ p d m) (n : ℕ)
    (x : (K C).total.X n) (p' q' : ℕ) (h : PLift (p' + q' = n))
    (hzero : ∀ a b (hab : PLift (a + b = n)), a < p' → x a b hab = 0) :
    ((deligneFilteredTotalHom_f C n).hom x p' q' h) =
      (((deligneFilteredTotalHom_diag C p').f q').hom (x p' q' h)) := by
  change (∑ a ∈ Finset.range (p' + 1), psiTerm C h.down x a) = _
  rw [Finset.sum_range_succ]
  have hprev : (∑ a ∈ Finset.range p', psiTerm C h.down x a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦
      have ha_lt : a < p' := Finset.mem_range.mp ha
      psiTerm_eq_zero_of_x_eq_zero C h.down x (Nat.le_of_lt ha_lt) (hzero a (n - a) _ ha_lt)
  rw [hprev, zero_add]
  funext σ
  exact psiTerm_diag C h.down x σ

/-- The column-filtered chain map `deligneFilteredTotalHom C : FilteredTotalHom (K C) (L C)`
constructed from the antisymmetrized local Frobenius splittings. -/
private noncomputable def deligneFilteredTotalHom (C : W2Cover κ p d m) :
    FilteredTotalHom (K C) (L C) where
  hom := CochainComplex.ofHom (deligneFilteredTotalHom_f C) (deligneFilteredTotalHom_comm C)
  diag := deligneFilteredTotalHom_diag C
  hfilt n x r hzero p' q' h hp' := by
    change (∑ a ∈ Finset.range (p' + 1), psiTerm C h.down x a) = 0
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha_le : a ≤ p' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact psiTerm_eq_zero_of_x_eq_zero C h.down x ha_le (hzero a (n - a) _ (by omega))
  hdiag := deligneFilteredTotalHom_hdiag C

/-- Every diagonal column map `(deligneFilteredTotalHom C).diag a` is a quasi-isomorphism when
`d < p` (by the Cartier isomorphism on each smooth affine intersection `C.B σ`). -/
private theorem quasiIso_deligneFilteredTotalHom_diag (C : W2Cover κ p d m) (hd : d < p)
    (a : ℕ) : QuasiIso ((deligneFilteredTotalHom C).diag a) := by
  have hK : ∀ i j, ((K C).col a).d i j = 0 := fun i j ↦ by
    by_cases h : i + 1 = j
    · subst h; exact CochainComplex.of_d _ _ i
    · exact HomologicalComplex.shape _ i j h
  refine quasiIso_of_zero_d_of_bijective_induced ((deligneFilteredTotalHom C).diag a) hK fun b ↦ ?_
  let Lcol := (L C).col a
  have hLd : ∀ (i : ℕ) (c : (L C).X a i) (σ : Fin (a + 1) → Fin m),
      ((Lcol.d i (i + 1)).hom c) σ = deRhamGradedDiff κ (C.B σ) i (c σ) := fun i c σ ↦ by
    have h1 : Lcol.d i (i + 1) = (L C).dv a i := CochainComplex.of_d _ _ i
    rw [h1]; rfl
  let sc_next : (ComplexShape.up ℕ).next b = b + 1 := (ComplexShape.up ℕ).next_eq' rfl
  let he3 : (Lcol.sc b).X₃ ≅ Lcol.X (b + 1) := Lcol.XIsoOfEq sc_next
  have hg : (Lcol.sc b).g ≫ he3.hom = Lcol.d b (b + 1) :=
    Lcol.d_comp_XIsoOfEq_hom sc_next b
  have hker_iff : ∀ c : (L C).X a b,
      c ∈ LinearMap.ker (Lcol.sc b).g.hom ↔
        ∀ σ : Fin (a + 1) → Fin m, c σ ∈ deRhamCocycle κ (C.B σ) b := fun c ↦ by
    change (Lcol.sc b).g.hom c = 0 ↔ ∀ σ, deRhamGradedDiff κ (C.B σ) b (c σ) = 0
    have hinj : Function.Injective he3.hom.hom :=
      (ModuleCat.mono_iff_injective he3.hom).mp inferInstance
    have h1 : ∀ σ, (he3.hom.hom ((Lcol.sc b).g.hom c)) σ = deRhamGradedDiff κ (C.B σ) b (c σ) :=
      fun σ ↦ (congrArg (fun f ↦ f.hom c σ) hg).trans (hLd b c σ)
    constructor
    · intro hc σ
      rw [← h1 σ, hc, map_zero]; rfl
    · intro hc
      apply hinj
      rw [map_zero]
      funext σ
      exact (h1 σ).trans (hc σ)
  let eKer : LinearMap.ker (Lcol.sc b).g.hom ≃ₗ[κ]
      (∀ σ : Fin (a + 1) → Fin m, ↥(deRhamCocycle κ (C.B σ) b)) :=
    { toFun := fun z σ ↦ ⟨z.1 σ, (hker_iff z.1).mp z.2 σ⟩
      invFun := fun z ↦ ⟨fun σ ↦ (z σ).1, (hker_iff _).mpr fun σ ↦ (z σ).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let toDR : LinearMap.ker (Lcol.sc b).g.hom →ₗ[κ]
      (∀ σ : Fin (a + 1) → Fin m, DeRhamCohomology κ (C.B σ) b) :=
    { toFun := fun z σ ↦ deRhamCohomologyMk κ (C.B σ) b (eKer z σ)
      map_add' := fun z₁ z₂ ↦ funext fun σ ↦ by
        change deRhamCohomologyMk κ (C.B σ) b (eKer z₁ σ + eKer z₂ σ) =
          deRhamCohomologyMk κ (C.B σ) b (eKer z₁ σ) + deRhamCohomologyMk κ (C.B σ) b (eKer z₂ σ)
        exact map_add _ _ _
      map_smul' := fun s z ↦ funext fun σ ↦ by
        change deRhamCohomologyMk κ (C.B σ) b (s • eKer z σ) =
          s • deRhamCohomologyMk κ (C.B σ) b (eKer z σ)
        exact map_smul _ _ _ }
  have hsurj_toDR : Function.Surjective toDR := by
    intro q
    have hq : ∀ σ, ∃ z : ↥(deRhamCocycle κ (C.B σ) b),
        deRhamCohomologyMk κ (C.B σ) b z = q σ := fun σ ↦
      deRhamCohomologyMk_surjective (R := κ) (S := C.B σ) b (q σ)
    choose z hz using hq
    refine ⟨eKer.symm z, ?_⟩
    funext σ
    exact hz σ
  have hker_toDR : LinearMap.ker toDR = LinearMap.range (Lcol.sc b).moduleCatToCycles := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      cases b with
      | zero =>
        refine ⟨0, Subtype.ext ?_⟩
        funext σ
        have hσ : deRhamCohomologyMk κ (C.B σ) 0 (eKer z σ) = 0 := congrFun hz σ
        rw [deRhamCohomologyMk_eq_zero_iff, deRhamCoboundary_zero, Submodule.mem_bot] at hσ
        have h0 : ((Lcol.sc 0).moduleCatToCycles 0).1 σ = 0 := by rw [map_zero]; rfl
        have hσ' : z.1 σ = 0 := hσ
        exact h0.trans hσ'.symm
      | succ m' =>
        have hcob : ∀ σ, ∃ u : ↥(⋀[C.B σ]^m' Ω[C.B σ⁄κ]),
            deRhamGradedDiff κ (C.B σ) m' u = z.1 σ := fun σ ↦ by
          have hσ : deRhamCohomologyMk κ (C.B σ) (m' + 1) (eKer z σ) = 0 := congrFun hz σ
          rw [deRhamCohomologyMk_eq_zero_iff] at hσ
          exact hσ
        choose u hu using hcob
        let sc_prev : (ComplexShape.up ℕ).prev (m' + 1) = m' :=
          (ComplexShape.up ℕ).prev_eq' rfl
        let he1 : Lcol.X m' ≅ (Lcol.sc (m' + 1)).X₁ := Lcol.XIsoOfEq sc_prev.symm
        have hf : he1.hom ≫ (Lcol.sc (m' + 1)).f = Lcol.d m' (m' + 1) :=
          Lcol.XIsoOfEq_hom_comp_d sc_prev.symm (m' + 1)
        refine ⟨he1.hom.hom u, Subtype.ext ?_⟩
        funext σ
        have h1 : ((Lcol.sc (m' + 1)).f.hom (he1.hom.hom u)) σ = (Lcol.d m' (m' + 1)).hom u σ :=
          congrArg (fun f ↦ f.hom u σ) hf
        exact h1.trans ((hLd m' u σ).trans (hu σ))
    · rintro ⟨y, rfl⟩
      funext σ
      cases b with
      | zero =>
        have hf0 : (Lcol.sc 0).f = 0 := Lcol.shape _ 0 (by simp [ComplexShape.up])
        have hy0 : ((Lcol.sc 0).moduleCatToCycles y).1 σ = 0 := by
          change ((Lcol.sc 0).f.hom y) σ = 0
          rw [hf0]; rfl
        have heq0 : eKer ((Lcol.sc 0).moduleCatToCycles y) σ = 0 := Subtype.ext hy0
        change deRhamCohomologyMk κ (C.B σ) 0 (eKer ((Lcol.sc 0).moduleCatToCycles y) σ) = 0
        rw [heq0, map_zero]
      | succ m' =>
        let sc_prev : (ComplexShape.up ℕ).prev (m' + 1) = m' :=
          (ComplexShape.up ℕ).prev_eq' rfl
        let he1 : Lcol.X m' ≅ (Lcol.sc (m' + 1)).X₁ := Lcol.XIsoOfEq sc_prev.symm
        have hf : he1.hom ≫ (Lcol.sc (m' + 1)).f = Lcol.d m' (m' + 1) :=
          Lcol.XIsoOfEq_hom_comp_d sc_prev.symm (m' + 1)
        have hsurj1 : Function.Surjective he1.hom.hom :=
          (ModuleCat.epi_iff_surjective he1.hom).mp inferInstance
        obtain ⟨u, rfl⟩ := hsurj1 y
        change deRhamCohomologyMk κ (C.B σ) (m' + 1) _ = 0
        rw [deRhamCohomologyMk_eq_zero_iff]
        refine ⟨u σ, ?_⟩
        have h1 : ((Lcol.sc (m' + 1)).f.hom (he1.hom.hom u)) σ = (Lcol.d m' (m' + 1)).hom u σ :=
          congrArg (fun f ↦ f.hom u σ) hf
        exact (hLd m' u σ).symm.trans h1.symm
  let eH : (Lcol.sc b).moduleCatLeftHomologyData.H ≃ₗ[κ]
      (∀ σ : Fin (a + 1) → Fin m, DeRhamCohomology κ (C.B σ) b) :=
    (Submodule.quotEquivOfEq _ _ hker_toDR.symm).trans
      (LinearMap.quotKerEquivOfSurjective toDR hsurj_toDR)
  have hbij_σ : ∀ σ : Fin (a + 1) → Fin m, Function.Bijective (invCartier κ p (C.B σ) b) :=
    fun σ ↦ by
      have _ : Algebra.Smooth κ (C.B σ) := smooth_B_of_cover C σ
      exact bijective_invCartier_of_smooth κ p (C.B σ) b
  have hbij : Function.Bijective (fun (c : ((K C).col a).X b) σ ↦ invCartier κ p (C.B σ) b (c σ)) :=
    ⟨fun c₁ c₂ h ↦ funext fun σ ↦ (hbij_σ σ).1 (congrFun h σ),
      fun q ↦ ⟨fun σ ↦ ((hbij_σ σ).2 (q σ)).choose,
        funext fun σ ↦ ((hbij_σ σ).2 (q σ)).choose_spec⟩⟩
  refine (Function.Bijective.of_comp_iff' eH.bijective _).mp ?_
  convert hbij using 1
  funext c σ
  change deRhamCohomologyMk κ (C.B σ) b
      ⟨antiAwProd κ p (C.hpush σ) b 0 (fun _ ↦ C.FW σ 0) (c σ), _⟩ =
    invCartier κ p (C.B σ) b (c σ)
  by_cases hbd : b ≤ d
  · exact deRhamCohomologyMk_antiAwProd_zero κ p (C.hpush σ) (by omega)
      (fun _ ↦ C.FW σ 0) (c σ)
  · have _ : Subsingleton ↥(⋀[C.B σ]^b Ω[C.B σ⁄κ]) := C.hvanish σ b (by omega)
    have _ : Subsingleton ↥(deRhamCocycle κ (C.B σ) b) := inferInstance
    have _ : Subsingleton (DeRhamCohomology κ (C.B σ) b) :=
      ⟨fun x y ↦ by
        obtain ⟨u, rfl⟩ := deRhamCohomologyMk_surjective (R := κ) (S := C.B σ) b x
        obtain ⟨v, rfl⟩ := deRhamCohomologyMk_surjective (R := κ) (S := C.B σ) b y
        exact congrArg _ (Subsingleton.elim u v)⟩
    exact Subsingleton.elim _ _

/-- **Algebraic Deligne–Illusie Frobenius Descent Theorem**: given simplicial `W₂`-lift cover data
`C : W2Cover κ p d m` with `d < p` and a total degree `n : ℕ`, if `H^a((L C).row b) = 0` for
all `a + b = n`, then `H^a((K C).row b) = 0` for all `a + b = n`. -/
theorem subsingleton_homology_K_row_of_L_rows (C : W2Cover κ p d m) (hd : d < p) (n : ℕ)
    (hL : ∀ a b : ℕ, a + b = n → Subsingleton (((L C).row b).homology a)) :
    ∀ a b : ℕ, a + b = n → Subsingleton (((K C).row b).homology a) := by
  have hqiso : QuasiIso (deligneFilteredTotalHom C).hom :=
    quasiIso_of_filteredTotalHom (deligneFilteredTotalHom C)
      (quasiIso_deligneFilteredTotalHom_diag C hd)
  have hLtot : Subsingleton ((L C).total.homology n) :=
    subsingleton_homology_total_of_rows n (L C) hL
  have hKtot : Subsingleton ((K C).total.homology n) := by
    have _ : IsIso (HomologicalComplex.homologyMap (deligneFilteredTotalHom C).hom n) :=
      (quasiIsoAt_iff_isIso_homologyMap (deligneFilteredTotalHom C).hom n).mp inferInstance
    exact (asIso (HomologicalComplex.homologyMap (deligneFilteredTotalHom C).hom n)).toLinearEquiv
      |>.toEquiv.subsingleton
  intro a b hab
  exact subsingleton_homology_row_of_subsingleton_homology_total_of_dv_zero
    b a (K C) (fun _ _ ↦ rfl) (hab.symm ▸ hKtot)

end SimplicialDeligneIllusie

end AlgebraicGeometry.Cohomology.DeligneBicomplex

end
