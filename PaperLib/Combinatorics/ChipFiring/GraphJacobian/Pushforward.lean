/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.GraphJacobian.Basic
public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.Defs

/-!
# Functorial Pushforward of Divisors and Jacobian Groups under Harmonic Morphisms

Divisor pushforward for arbitrary Serre-graph morphisms, the Laplacian intertwining formula
for harmonic morphisms, the induced surjective homomorphism on Jacobian groups, the
kernel-index formula for Jacobian orders and spanning-tree counts, specializations to harmonic
Galois covers, and a concrete non-free witness on `PaperLib.HarmonicCover.bananaTwoProj`.

## Main declarations

* `PaperLib.SerreGraph.Hom.pushforwardDiv`, `PaperLib.SerreGraph.Hom.pushforwardDegZero`:
  functorial pushforward on integer divisors and degree-zero divisors.
* `PaperLib.SerreGraph.Hom.IsHarmonic.pushforwardDiv_laplacianMap_single`,
  `PaperLib.SerreGraph.Hom.IsHarmonic.pushforwardDiv_laplacianMap`,
  `PaperLib.SerreGraph.Hom.IsHarmonic.pushforwardDegZero_mem_principalDivisors`:
  harmonic intertwining of the graph Laplacian and preservation of principal divisors.
* `PaperLib.SerreGraph.Hom.IsHarmonic.pushforwardJacobian`,
  `PaperLib.SerreGraph.Hom.IsHarmonic.pushforwardJacobian_surjective`,
  `PaperLib.SerreGraph.Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul`,
  `PaperLib.SerreGraph.Hom.IsHarmonic.natCard_jacobianGroup_dvd`,
  `PaperLib.SerreGraph.Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul_spanningTreeCount`:
  induced Jacobian pushforward homomorphism, surjectivity, and kernel-order / spanning-tree
  index formulas.
* `PaperLib.SerreGraph.IsHarmonicCover.pushforwardJacobian_surjective`,
  `PaperLib.SerreGraph.IsHarmonicCover.natCard_ker_pushforwardJacobian_mul`,
  `PaperLib.SerreGraph.IsHarmonicCover.natCard_jacobianGroup_dvd`,
  `PaperLib.SerreGraph.IsHarmonicCover.natCard_ker_pushforwardJacobian_mul_spanningTreeCount`:
  specializations to harmonic Galois covers.
* `PaperLib.SerreGraph.natCard_segment_jacobianGroup`,
  `PaperLib.SerreGraph.natCard_bananaTwo_jacobianGroup`,
  `PaperLib.SerreGraph.pushforwardJacobian_bananaTwoProj_surjective`,
  `PaperLib.SerreGraph.natCard_ker_pushforwardJacobian_bananaTwoProj`:
  concrete non-free degree-2 cover results on `PaperLib.HarmonicCover.bananaTwoProj`.

## References

Standard theory of harmonic morphisms and Albanese/Picard functoriality of graph Jacobians
(Baker--Norine, *Harmonic morphisms and hyperelliptic graphs*, 2009; Urakawa, 2000;
Corry--Perkinson, *Divisors and Sandpiles*).
-/

public section

open scoped Graph

universe u v w x y z

namespace PaperLib.SerreGraph

open TauCeti (SerreGraph)
open TauCeti.SerreGraph

/-! ### Divisor Pushforward -/

section PushforwardDiv

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}} {Θ : SerreGraph.{y, z}}

private lemma pushforwardDiv_finsum_eq_sum_filter [Fintype Γ'.V] [DecidableEq Γ.V]
    (f : Γ'.Hom Γ) (a : Γ'.V → ℤ) (v : Γ.V) :
    (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, a v') =
      ∑ v' ∈ Finset.univ.filter (fun v' ↦ f.mapV v' = v), a v' := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  congr 1; ext v'; simp

/-- The pushforward homomorphism `f_* : (Γ'.V → ℤ) →+ (Γ.V → ℤ)` on integer divisors induced by
a Serre-graph morphism `f : Γ'.Hom Γ` from a finite-vertex Serre graph `Γ'`. -/
noncomputable def Hom.pushforwardDiv [Finite Γ'.V] (f : Γ'.Hom Γ) :
    (Γ'.V → ℤ) →+ (Γ.V → ℤ) where
  toFun a v := ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, a v'
  map_zero' := by ext v; simp
  map_add' a₁ a₂ := by
    classical
    let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
    ext v
    simp only [Pi.add_apply, pushforwardDiv_finsum_eq_sum_filter, Finset.sum_add_distrib]

/-- Definitional unfolding of `PaperLib.SerreGraph.Hom.pushforwardDiv`. -/
theorem Hom.pushforwardDiv_def [Finite Γ'.V] (f : Γ'.Hom Γ) :
    (Hom.pushforwardDiv f : (Γ'.V → ℤ) → (Γ.V → ℤ)) =
      fun a v ↦ ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, a v' := by rfl

/-- Evaluation formula for `PaperLib.SerreGraph.Hom.pushforwardDiv`. -/
@[simp, grind =]
theorem Hom.pushforwardDiv_apply [Finite Γ'.V] (f : Γ'.Hom Γ) (a : Γ'.V → ℤ) (v : Γ.V) :
    Hom.pushforwardDiv f a v = ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, a v' := by rfl

/-- Pushing forward a single-vertex divisor `Pi.single v' k` yields `Pi.single (f.mapV v') k`. -/
@[simp, grind =]
theorem Hom.pushforwardDiv_single [Finite Γ'.V] [DecidableEq Γ'.V] [DecidableEq Γ.V]
    (f : Γ'.Hom Γ) (v' : Γ'.V) (k : ℤ) :
    Hom.pushforwardDiv f (Pi.single v' k) = Pi.single (f.mapV v') k := by
  let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
  ext v
  rw [Hom.pushforwardDiv_apply, pushforwardDiv_finsum_eq_sum_filter]
  by_cases hv : f.mapV v' = v
  · rw [Finset.sum_eq_single v' (fun _ _ hw' ↦ by simp [Pi.single_eq_of_ne hw'])
      (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv⟩)))]
    simp [hv]
  · rw [Pi.single_eq_of_ne (Ne.symm hv)]
    refine Finset.sum_eq_zero fun w' hw' ↦ ?_
    rw [Pi.single_eq_of_ne fun (h : w' = v') ↦ hv (h ▸ (Finset.mem_filter.mp hw').2)]

/-- The identity morphism induces the identity divisor pushforward. -/
@[simp, grind =]
theorem Hom.pushforwardDiv_id (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    Hom.pushforwardDiv (TauCeti.SerreGraph.Hom.id Γ) = AddMonoidHom.id (Γ.V → ℤ) := by
  refine DFunLike.ext _ _ fun a ↦ funext fun v ↦ ?_
  have hset : {v' : Γ.V | (TauCeti.SerreGraph.Hom.id Γ).mapV v' = v} = {v} := by
    ext v'; simp [TauCeti.SerreGraph.Hom.id_mapV]
  rw [AddMonoidHom.id_apply, Hom.pushforwardDiv_apply, hset, finsum_mem_singleton]

/-- Divisor pushforward is functorial under morphism composition. -/
@[simp, grind =]
theorem Hom.pushforwardDiv_comp [Finite Γ'.V] [Finite Γ.V]
    (g : Γ.Hom Θ) (f : Γ'.Hom Γ) :
    Hom.pushforwardDiv (TauCeti.SerreGraph.Hom.comp g f) =
      (Hom.pushforwardDiv g).comp (Hom.pushforwardDiv f) := by
  classical
  let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  refine DFunLike.ext _ _ fun a ↦ funext fun w ↦ ?_
  rw [AddMonoidHom.comp_apply, Hom.pushforwardDiv_apply, Hom.pushforwardDiv_apply,
    pushforwardDiv_finsum_eq_sum_filter, pushforwardDiv_finsum_eq_sum_filter]
  simp_rw [Hom.pushforwardDiv_apply f, pushforwardDiv_finsum_eq_sum_filter,
    TauCeti.SerreGraph.Hom.comp_mapV, Function.comp_apply]
  let s := Finset.univ.filter (fun v' : Γ'.V ↦ g.mapV (f.mapV v') = w)
  let t := Finset.univ.filter (fun v : Γ.V ↦ g.mapV v = w)
  have hmaps : ∀ v' ∈ s, f.mapV v' ∈ t := fun v' hv' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv').2⟩
  symm
  calc
    ∑ v ∈ t, ∑ v' ∈ Finset.univ.filter (fun v' ↦ f.mapV v' = v), a v'
      = ∑ v ∈ t, ∑ v' ∈ s.filter (fun v' ↦ f.mapV v' = v), a v' := by
        refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr (by
          ext v'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
          exact ⟨fun h ↦ ⟨by rw [h]; exact (Finset.mem_filter.mp hv).2, h⟩, fun h ↦ h.2⟩)
          fun _ _ ↦ rfl
    _ = ∑ v' ∈ s, a v' := Finset.sum_fiberwise_of_maps_to hmaps a

/-- Divisor pushforward preserves total divisor degree. -/
@[simp, grind =]
theorem Hom.divisorDeg_pushforwardDiv [Finite Γ'.V] [Finite Γ.V]
    (f : Γ'.Hom Γ) (a : Γ'.V → ℤ) :
    divisorDeg Γ (Hom.pushforwardDiv f a) = divisorDeg Γ' a := by
  classical
  let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [divisorDeg_eq_sum Γ, divisorDeg_eq_sum Γ']
  simp_rw [Hom.pushforwardDiv_apply f, pushforwardDiv_finsum_eq_sum_filter]
  exact Finset.sum_fiberwise Finset.univ f.mapV a

/-- Restriction of `Hom.pushforwardDiv f` to degree-zero divisors between finite-vertex Serre
graphs. -/
noncomputable def Hom.pushforwardDegZero [Finite Γ'.V] [Finite Γ.V] (f : Γ'.Hom Γ) :
    degZeroDivisor Γ' →+ degZeroDivisor Γ :=
  ((Hom.pushforwardDiv f).comp (degZeroDivisor Γ').subtype).codRestrict (degZeroDivisor Γ)
    fun d ↦ by
      rw [mem_degZeroDivisor_iff, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        Hom.divisorDeg_pushforwardDiv f, divisorDeg_eq_zero_of_mem_degZeroDivisor Γ' d.2]

/-- Definitional unfolding of `PaperLib.SerreGraph.Hom.pushforwardDegZero`. -/
theorem Hom.pushforwardDegZero_def [Finite Γ'.V] [Finite Γ.V] (f : Γ'.Hom Γ) :
    Hom.pushforwardDegZero f =
      ((Hom.pushforwardDiv f).comp (degZeroDivisor Γ').subtype).codRestrict (degZeroDivisor Γ)
        fun d ↦ by
          rw [mem_degZeroDivisor_iff, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
            Hom.divisorDeg_pushforwardDiv f,
            divisorDeg_eq_zero_of_mem_degZeroDivisor Γ' d.2] := by rfl

/-- Coercion of `Hom.pushforwardDegZero f d` to `Γ.V → ℤ` equals `Hom.pushforwardDiv f d.1`. -/
@[simp, grind =]
theorem Hom.pushforwardDegZero_apply [Finite Γ'.V] [Finite Γ.V] (f : Γ'.Hom Γ)
    (d : degZeroDivisor Γ') :
    (Hom.pushforwardDegZero f d : Γ.V → ℤ) = Hom.pushforwardDiv f d.1 := by rfl

end PushforwardDiv

/-! ### Harmonic Laplacian Intertwining -/

section HarmonicLaplacian

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}}

private def revDartPairEquiv (Γ : SerreGraph.{u, v}) (a b : Γ.V) :
    {e : Γ.E // Γ.src e = a ∧ Γ.tgt e = b} ≃ {e : Γ.E // Γ.src e = b ∧ Γ.tgt e = a} where
  toFun e := ⟨Γ.rev e.1, by simp [e.2.2], by simp [e.2.1]⟩
  invFun e := ⟨Γ.rev e.1, by simp [e.2.2], by simp [e.2.1]⟩
  left_inv e := Subtype.ext (Γ.rev_rev e.1)
  right_inv e := Subtype.ext (Γ.rev_rev e.1)

private lemma laplacianMap_single_one [Finite Γ.V] [Finite Γ.E] [DecidableEq Γ.V]
    (u v : Γ.V) :
    laplacianMap Γ (Pi.single v (1 : ℤ)) u = laplacianMatrix Γ u v := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [laplacianMap_apply Γ, finsum_eq_sum_of_fintype,
    Finset.sum_eq_single v (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (by simp)]
  simp

private lemma harmonic_sum_fiber_adj [Finite Γ'.V] [Finite Γ'.E] [Finite Γ.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg)
    (v' : Γ'.V) (u : Γ.V) :
    (∑ᶠ u' ∈ {u' : Γ'.V | f.mapV u' = u},
        Nat.card {e' : Γ'.E // Γ'.src e' = u' ∧ Γ'.tgt e' = v'}) =
      deg v' * Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = f.mapV v'} := by
  classical
  let _ : Fintype {u' : Γ'.V | f.mapV u' = u} := Fintype.ofFinite _
  let _ : ∀ u' : {u' : Γ'.V | f.mapV u' = u},
      Fintype {d' : Γ'.E // Γ'.src d' = v' ∧ Γ'.tgt d' = u'.1} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u} := Fintype.ofFinite _
  let _ : ∀ e : {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u},
      Fintype {d' : Γ'.E // Γ'.src d' = v' ∧ f.mapE d' = e.1} := fun _ ↦ Fintype.ofFinite _
  let eqv₁ : (u' : {u' : Γ'.V | f.mapV u' = u}) ×
      {d' : Γ'.E // Γ'.src d' = v' ∧ Γ'.tgt d' = u'.1} ≃
      {d' : Γ'.E // Γ'.src d' = v' ∧ f.mapV (Γ'.tgt d') = u} :=
    { toFun p := ⟨p.2.1, p.2.2.1, by rw [p.2.2.2]; exact p.1.2⟩
      invFun d' := ⟨⟨Γ'.tgt d'.1, d'.2.2⟩, ⟨d'.1, d'.2.1, rfl⟩⟩
      left_inv p := by
        rcases p with ⟨⟨u', _⟩, d', hs, ht⟩
        have h0 : Γ'.tgt d' = u' := ht; subst h0; rfl
      right_inv _ := rfl }
  let eqv₂ : {d' : Γ'.E // Γ'.src d' = v' ∧ f.mapV (Γ'.tgt d') = u} ≃
      (e : {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u}) ×
        {d' : Γ'.E // Γ'.src d' = v' ∧ f.mapE d' = e.1} :=
    { toFun d' := ⟨⟨f.mapE d'.1, by rw [f.map_src, d'.2.1], by rw [f.map_tgt, d'.2.2]⟩,
        ⟨d'.1, d'.2.1, rfl⟩⟩
      invFun p := ⟨p.2.1, p.2.2.1, by rw [← f.map_tgt, p.2.2.2]; exact p.1.2.2⟩
      left_inv _ := rfl
      right_inv p := by
        rcases p with ⟨⟨e, hs, ht⟩, ⟨d', hd', he⟩⟩
        dsimp only at he; subst he; rfl }
  have hrev' : ∀ u' : {u' : Γ'.V | f.mapV u' = u},
      Nat.card {e' : Γ'.E // Γ'.src e' = u'.1 ∧ Γ'.tgt e' = v'} =
        Nat.card {d' : Γ'.E // Γ'.src d' = v' ∧ Γ'.tgt d' = u'.1} := fun u' ↦
    Nat.card_congr (revDartPairEquiv Γ' u'.1 v')
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  calc
    ∑ u' : {u' : Γ'.V | f.mapV u' = u}, Nat.card {e' : Γ'.E // Γ'.src e' = u'.1 ∧ Γ'.tgt e' = v'}
      = ∑ u' : {u' : Γ'.V | f.mapV u' = u},
          Nat.card {d' : Γ'.E // Γ'.src d' = v' ∧ Γ'.tgt d' = u'.1} :=
        Finset.sum_congr rfl fun u' _ ↦ hrev' u'
    _ = Nat.card ((u' : {u' : Γ'.V | f.mapV u' = u}) ×
          {d' : Γ'.E // Γ'.src d' = v' ∧ Γ'.tgt d' = u'.1}) := by rw [Nat.card_sigma]
    _ = Nat.card ((e : {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u}) ×
          {d' : Γ'.E // Γ'.src d' = v' ∧ f.mapE d' = e.1}) :=
        Nat.card_congr (eqv₁.trans eqv₂)
    _ = ∑ e : {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u},
          Nat.card {d' : Γ'.E // Γ'.src d' = v' ∧ f.mapE d' = e.1} := by rw [Nat.card_sigma]
    _ = ∑ _ : {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u}, deg v' :=
        Finset.sum_congr rfl fun e _ ↦ hf.local_balancing v' e.1 e.2.1
    _ = deg v' * Nat.card {e : Γ.E // Γ.src e = f.mapV v' ∧ Γ.tgt e = u} := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
    _ = deg v' * Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = f.mapV v'} := by
        rw [Nat.card_congr (revDartPairEquiv Γ (f.mapV v') u)]

/-- **Harmonic Laplacian Intertwining** on single-vertex generators: for a harmonic morphism
`f : Γ'.Hom Γ` with local degree `deg`, `(f_* ∘ L_{Γ'})(v') = deg v' • (L_Γ ∘ f_*)(v')`. -/
theorem Hom.IsHarmonic.pushforwardDiv_laplacianMap_single [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] [DecidableEq Γ'.V] [DecidableEq Γ.V]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg)
    (v' : Γ'.V) :
    Hom.pushforwardDiv f (laplacianMap Γ' (Pi.single v' (1 : ℤ))) =
      (deg v' : ℤ) • laplacianMap Γ (Pi.single (f.mapV v') (1 : ℤ)) := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let lhs := Hom.pushforwardDiv f (laplacianMap Γ' (Pi.single v' (1 : ℤ)))
  let rhs := (deg v' : ℤ) • laplacianMap Γ (Pi.single (f.mapV v') (1 : ℤ))
  have hne : ∀ {u : Γ.V}, u ≠ f.mapV v' → lhs u = rhs u := fun {u} hu ↦ by
    have hlhs : lhs u =
        -(∑ᶠ u' ∈ {u' : Γ'.V | f.mapV u' = u},
          (Nat.card {e' : Γ'.E // Γ'.src e' = u' ∧ Γ'.tgt e' = v'} : ℤ)) := by
      rw [show lhs u = ∑ᶠ u' ∈ {u' : Γ'.V | f.mapV u' = u}, laplacianMatrix Γ' u' v' from by
        simp only [lhs, Hom.pushforwardDiv_apply]
        exact finsum_mem_congr rfl fun u' _ ↦ laplacianMap_single_one u' v']
      rw [← finsum_mem_neg_distrib (hs := Set.toFinite _)]
      refine finsum_mem_congr rfl fun u' hu' ↦ ?_
      have hne' : u' ≠ v' := fun h ↦ hu (hu'.symm.trans (congrArg f.mapV h))
      rw [laplacianMatrix_apply_of_ne Γ' hne']
    have hnat := harmonic_sum_fiber_adj hf v' u
    have hfin : {u' : Γ'.V | f.mapV u' = u}.Finite := Set.toFinite _
    have hcast :
        (∑ᶠ u' ∈ {u' : Γ'.V | f.mapV u' = u},
          (Nat.card {e' : Γ'.E // Γ'.src e' = u' ∧ Γ'.tgt e' = v'} : ℤ)) =
          ((∑ᶠ u' ∈ {u' : Γ'.V | f.mapV u' = u},
            Nat.card {e' : Γ'.E // Γ'.src e' = u' ∧ Γ'.tgt e' = v'} : ℕ) : ℤ) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
        finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
    rw [hlhs, hcast, hnat, Nat.cast_mul]
    simp only [rhs, Pi.smul_apply, smul_eq_mul, laplacianMap_single_one,
      laplacianMatrix_apply_of_ne Γ hu, mul_neg]
  ext u
  by_cases hu : u = f.mapV v'
  · subst hu
    have hsum_lhs : ∑ w : Γ.V, lhs w = 0 := by
      rw [← divisorDeg_eq_sum Γ lhs]
      dsimp only [lhs]; rw [Hom.divisorDeg_pushforwardDiv f, divisorDeg_laplacianMap Γ']
    have hsum_rhs : ∑ w : Γ.V, rhs w = 0 := by
      rw [← divisorDeg_eq_sum Γ rhs]
      dsimp only [rhs]; rw [map_zsmul, divisorDeg_laplacianMap Γ, smul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f.mapV v'))] at hsum_lhs hsum_rhs
    have herase : ∑ w ∈ Finset.univ.erase (f.mapV v'), lhs w =
        ∑ w ∈ Finset.univ.erase (f.mapV v'), rhs w :=
      Finset.sum_congr rfl fun w hw ↦ hne (Finset.mem_erase.mp hw).1
    linear_combination hsum_lhs - hsum_rhs - herase
  · exact hne hu

/-- **Harmonic Laplacian Intertwining** on arbitrary integer divisors `x : Γ'.V → ℤ`:
`Hom.pushforwardDiv f (laplacianMap Γ' x) =
laplacianMap Γ (fun v ↦ ∑_{f(v')=v} deg v' * x v')`. -/
theorem Hom.IsHarmonic.pushforwardDiv_laplacianMap [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) (x : Γ'.V → ℤ) :
    Hom.pushforwardDiv f (laplacianMap Γ' x) =
      laplacianMap Γ (fun v ↦ ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, (deg v' : ℤ) * x v') := by
  classical
  let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
  have hx : x = ∑ v' : Γ'.V, x v' • Pi.single v' (1 : ℤ) := by
    ext w'; simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [hx]
  rw [map_sum, map_sum]
  simp_rw [map_zsmul, Hom.IsHarmonic.pushforwardDiv_laplacianMap_single hf, smul_smul, ← map_zsmul,
    ← map_sum]
  congr 1; ext v
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hfin : (Set.toFinite {v' : Γ'.V | f.mapV v' = v}).toFinset =
      Finset.univ.filter (fun v' ↦ f.mapV v' = v) := by
    ext v'; simp
  rw [hfin, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v' _ ↦ by
    by_cases hv : v = f.mapV v' <;> simp [hv, eq_comm, mul_comm]

/-- A harmonic morphism sends principal divisors on `Γ'` to principal divisors on `Γ`. -/
theorem Hom.IsHarmonic.pushforwardDegZero_mem_principalDivisors [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg)
    {d : degZeroDivisor Γ'} (hd : d ∈ principalDivisors Γ') :
    Hom.pushforwardDegZero f d ∈ principalDivisors Γ := by
  obtain ⟨x, hx⟩ := (mem_principalDivisors_iff Γ' d).mp hd
  refine (mem_principalDivisors_iff Γ (Hom.pushforwardDegZero f d)).mpr
    ⟨fun v ↦ ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, (deg v' : ℤ) * x v', ?_⟩
  rw [Hom.pushforwardDegZero_apply, ← hx, Hom.IsHarmonic.pushforwardDiv_laplacianMap hf x]

end HarmonicLaplacian

/-! ### Induced Jacobian Pushforward, Surjectivity, and Kernel Index -/

section PushforwardJacobian

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}}

/-- The induced pushforward homomorphism `f_* : JacobianGroup Γ' →+ JacobianGroup Γ` of a
harmonic morphism `f : Γ'.Hom Γ`. -/
noncomputable def Hom.IsHarmonic.pushforwardJacobian [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) :
    JacobianGroup Γ' →+ JacobianGroup Γ :=
  QuotientAddGroup.map (principalDivisors Γ') (principalDivisors Γ) (Hom.pushforwardDegZero f)
    fun _ hx ↦ Hom.IsHarmonic.pushforwardDegZero_mem_principalDivisors hf hx

/-- Definitional unfolding of `PaperLib.SerreGraph.Hom.IsHarmonic.pushforwardJacobian`. -/
theorem Hom.IsHarmonic.pushforwardJacobian_def [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) :
    Hom.IsHarmonic.pushforwardJacobian hf =
      QuotientAddGroup.map (principalDivisors Γ') (principalDivisors Γ)
        (Hom.pushforwardDegZero f)
        fun _ hx ↦ Hom.IsHarmonic.pushforwardDegZero_mem_principalDivisors hf hx := by rfl

/-- Evaluation of `pushforwardJacobian` on a divisor class `QuotientAddGroup.mk d`. -/
@[simp, grind =]
theorem Hom.IsHarmonic.pushforwardJacobian_mk [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) (d : degZeroDivisor Γ') :
    Hom.IsHarmonic.pushforwardJacobian hf (QuotientAddGroup.mk d) =
      QuotientAddGroup.mk (Hom.pushforwardDegZero f d) := by rfl

/-- For a harmonic morphism `f : Γ'.Hom Γ` from a nonempty finite graph into a connected finite
graph, `pushforwardJacobian` is surjective. -/
theorem Hom.IsHarmonic.pushforwardJacobian_surjective [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) (hΓ : Γ.Connected) [Nonempty Γ'.V] :
    Function.Surjective (Hom.IsHarmonic.pushforwardJacobian hf) := by
  classical
  let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
  have hsurj : Function.Surjective f.mapV := hf.surjective_mapV hΓ
  let s : Γ.V → Γ'.V := fun v ↦ (hsurj v).choose
  have hs : ∀ v, f.mapV (s v) = v := fun v ↦ (hsurj v).choose_spec
  intro q
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective q
  let d' : Γ'.V → ℤ := fun v' ↦ if v' = s (f.mapV v') then d.1 (f.mapV v') else 0
  have hpush : Hom.pushforwardDiv f d' = d.1 := by
    ext v
    rw [Hom.pushforwardDiv_apply, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    rw [Finset.sum_eq_single (s v)]
    · simp [d', hs v]
    · intro w' hw' hne
      have hfw : f.mapV w' = v := by simpa using hw'
      simp [d', hfw, hne]
    · intro hmem
      exact False.elim (hmem ((Set.toFinite _).mem_toFinset.mpr (hs v)))
  have hd' : d' ∈ degZeroDivisor Γ' := by
    rw [mem_degZeroDivisor_iff Γ', ← Hom.divisorDeg_pushforwardDiv f d', hpush]
    exact divisorDeg_eq_zero_of_mem_degZeroDivisor Γ d.2
  refine ⟨QuotientAddGroup.mk ⟨d', hd'⟩, ?_⟩
  rw [Hom.IsHarmonic.pushforwardJacobian_mk hf]
  exact congrArg QuotientAddGroup.mk (Subtype.ext hpush)

/-- For a harmonic morphism between connected finite Serre graphs,
`Nat.card ker(f_*) * Nat.card Jac(Γ) = Nat.card Jac(Γ')`. -/
theorem Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) (hΓ' : Γ'.Connected) (hΓ : Γ.Connected) :
    Nat.card (Hom.IsHarmonic.pushforwardJacobian hf).ker * Nat.card (JacobianGroup Γ) =
      Nat.card (JacobianGroup Γ') := by
  have _ : Nonempty Γ'.V := (Γ'.connected_iff.mp hΓ').1
  exact AddSubgroup.card_ker_mul_card_of_surjective
    (Hom.IsHarmonic.pushforwardJacobian_surjective hf hΓ)

/-- For a harmonic morphism between connected finite Serre graphs,
`Nat.card (JacobianGroup Γ) ∣ Nat.card (JacobianGroup Γ')`. -/
theorem Hom.IsHarmonic.natCard_jacobianGroup_dvd [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) (hΓ' : Γ'.Connected) (hΓ : Γ.Connected) :
    Nat.card (JacobianGroup Γ) ∣ Nat.card (JacobianGroup Γ') :=
  Dvd.intro_left _ (Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul hf hΓ' hΓ)

/-- Spanning-tree form of the kernel-index formula for a harmonic morphism between connected
finite Serre graphs. -/
theorem Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul_spanningTreeCount
    [Finite Γ'.V] [Finite Γ'.E] [Finite Γ.V] [Finite Γ.E] {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ}
    (hf : PaperLib.HarmonicCover.Hom.IsHarmonic f deg) (hΓ' : Γ'.Connected) (hΓ : Γ.Connected) :
    Nat.card (Hom.IsHarmonic.pushforwardJacobian hf).ker * Γ.toGraph.spanningTreeCount =
      Γ'.toGraph.spanningTreeCount := by
  rw [← natCard_jacobianGroup_eq_spanningTreeCount Γ hΓ,
    ← natCard_jacobianGroup_eq_spanningTreeCount Γ' hΓ']
  exact Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul hf hΓ' hΓ

section HarmonicCover

variable {G : Type y} [Group G]

/-- Every harmonic $G$-cover into a connected finite graph induces a surjective Jacobian
pushforward. -/
theorem IsHarmonicCover.pushforwardJacobian_surjective [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : PaperLib.HarmonicCover.IsHarmonicCover p deg α) (hΓ : Γ.Connected) :
    Function.Surjective (Hom.IsHarmonic.pushforwardJacobian hcov.harmonic) := by
  obtain ⟨v⟩ := (Γ.connected_iff.mp hΓ).1
  obtain ⟨v', _⟩ := hcov.surjective_mapV v
  have _ : Nonempty Γ'.V := ⟨v'⟩
  exact Hom.IsHarmonic.pushforwardJacobian_surjective hcov.harmonic hΓ

/-- For a harmonic $G$-cover with connected finite total graph,
`Nat.card ker(p_*) * Nat.card Jac(Γ) = Nat.card Jac(Γ')`. -/
theorem IsHarmonicCover.natCard_ker_pushforwardJacobian_mul [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : PaperLib.HarmonicCover.IsHarmonicCover p deg α) (hΓ' : Γ'.Connected) :
    Nat.card (Hom.IsHarmonic.pushforwardJacobian hcov.harmonic).ker * Nat.card (JacobianGroup Γ) =
      Nat.card (JacobianGroup Γ') :=
  Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul hcov.harmonic hΓ'
    (p.connected_of_surjective hcov.surjective_mapV hΓ')

/-- For a harmonic $G$-cover with connected finite total graph,
`Nat.card (JacobianGroup Γ) ∣ Nat.card (JacobianGroup Γ')`. -/
theorem IsHarmonicCover.natCard_jacobianGroup_dvd [Finite Γ'.V] [Finite Γ'.E]
    [Finite Γ.V] [Finite Γ.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : PaperLib.HarmonicCover.IsHarmonicCover p deg α) (hΓ' : Γ'.Connected) :
    Nat.card (JacobianGroup Γ) ∣ Nat.card (JacobianGroup Γ') :=
  Dvd.intro_left _ (IsHarmonicCover.natCard_ker_pushforwardJacobian_mul hcov hΓ')

/-- Spanning-tree form of the kernel-index formula for a harmonic $G$-cover with connected
finite total graph. -/
theorem IsHarmonicCover.natCard_ker_pushforwardJacobian_mul_spanningTreeCount
    [Finite Γ'.V] [Finite Γ'.E] [Finite Γ.V] [Finite Γ.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : PaperLib.HarmonicCover.IsHarmonicCover p deg α) (hΓ' : Γ'.Connected) :
    Nat.card (Hom.IsHarmonic.pushforwardJacobian hcov.harmonic).ker *
        Γ.toGraph.spanningTreeCount =
      Γ'.toGraph.spanningTreeCount :=
  Hom.IsHarmonic.natCard_ker_pushforwardJacobian_mul_spanningTreeCount hcov.harmonic hΓ'
    (p.connected_of_surjective hcov.surjective_mapV hΓ')

end HarmonicCover

end PushforwardJacobian

/-! ### Concrete Non-Free Witness (`bananaTwoProj : bananaTwo.Hom segment`) -/

section Witness

/-- `segment` has finitely many vertices. -/
local instance instFiniteSegmentVPushforward : Finite segment.V := inferInstanceAs (Finite Bool)

/-- `segment` has finitely many darts. -/
local instance instFiniteSegmentEPushforward : Finite segment.E := inferInstanceAs (Finite Bool)

private lemma restrict_singleton_connected_of_two_verts {Γ : SerreGraph.{u, v}} {u v : Γ.V}
    (huv : ∀ w : Γ.V, w = u ∨ w = v) {e : Γ.Edge} (he : Γ.toGraph.IsLink e u v) :
    (Γ.toGraph.restrict {e}).Connected := by
  refine Graph.connected_iff_forall_reachable.mpr
    ⟨⟨u, by rw [Graph.vertexSet_restrict, vertexSet_toGraph]; trivial⟩, fun x y hx _ ↦ ?_⟩
  have hl : (Γ.toGraph.restrict {e}).IsLink e u v :=
    (Graph.restrict_isLink _ _ _ _ _).mpr ⟨Set.mem_singleton e, he⟩
  rcases huv x with rfl | rfl <;> rcases huv y with rfl | rfl
  · exact Graph.Reachable.refl hx
  · exact hl.reachable
  · exact hl.symm.reachable
  · exact Graph.Reachable.refl hx

private lemma finite_vertexSet_toGraph (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    Finite V(Γ.toGraph) := by rw [vertexSet_toGraph]; exact Set.finite_univ.to_subtype

private lemma finite_edgeSet_toGraph (Γ : SerreGraph.{u, v}) [Finite Γ.E] :
    Finite E(Γ.toGraph) := by
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  rw [edgeSet_toGraph]; exact Set.finite_univ.to_subtype

/-- The segment graph has `Nat.card (JacobianGroup segment) = 1`. -/
theorem natCard_segment_jacobianGroup : Nat.card (JacobianGroup segment) = 1 := by
  have _ := finite_vertexSet_toGraph segment; have _ := finite_edgeSet_toGraph segment
  have hVcard : V(segment.toGraph).ncard = 2 := by
    rw [segment.vertexSet_toGraph, Set.ncard_univ]
    change Nat.card Bool = 2; rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  let e₀ := segment.edge false
  have hE_all : ∀ q : segment.Edge, q = e₀ := fun q ↦ by
    obtain ⟨b, rfl⟩ := segment.edge_surjective q
    cases b <;> [rfl; exact by simpa [segment_rev] using segment.edge_rev false]
  have hlink : segment.toGraph.IsLink e₀ (false : segment.V) true :=
    (segment.toGraph_isLink _ _ _).mpr (segment.edgeEnds_edge false |>.trans rfl)
  have hst : segment.toGraph.spanningTreeSets = {{e₀}} := by
    ext T
    rw [segment.toGraph.mem_spanningTreeSets_iff_connected_and_ncard, hVcard,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
      rw [hE_all q]
    · subst h
      exact ⟨by simp, restrict_singleton_connected_of_two_verts
        (fun b ↦ (Bool.eq_false_or_eq_true b).symm) hlink, by simp⟩
  have hcnt : segment.toGraph.spanningTreeCount = 1 := by
    rw [Graph.spanningTreeCount_def, hst, Set.ncard_singleton]
  rw [natCard_jacobianGroup_eq_spanningTreeCount segment segment_isTree.connected, hcnt]

/-- The 2-edge banana graph has `Nat.card (JacobianGroup PaperLib.HarmonicCover.bananaTwo) = 2`. -/
theorem natCard_bananaTwo_jacobianGroup :
    Nat.card (JacobianGroup PaperLib.HarmonicCover.bananaTwo) = 2 := by
  have _ := finite_vertexSet_toGraph PaperLib.HarmonicCover.bananaTwo
  have _ := finite_edgeSet_toGraph PaperLib.HarmonicCover.bananaTwo
  have hVcard : V(PaperLib.HarmonicCover.bananaTwo.toGraph).ncard = 2 := by
    rw [PaperLib.HarmonicCover.bananaTwo.vertexSet_toGraph, Set.ncard_univ]
    change Nat.card Bool = 2; rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  let e₀ := PaperLib.HarmonicCover.bananaTwo.edge (false, false)
  let e₁ := PaperLib.HarmonicCover.bananaTwo.edge (false, true)
  have he_ne : e₀ ≠ e₁ := fun h ↦ by
    rcases (PaperLib.HarmonicCover.bananaTwo.edge_eq_iff (false, false) (false, true)).mp h with
      h1 | h1
    · have h2 := congrArg Prod.snd h1; simp at h2
    · rw [PaperLib.HarmonicCover.bananaTwo_rev] at h1
      have h2 := congrArg Prod.snd h1; simp at h2
  have hE_all : ∀ q : PaperLib.HarmonicCover.bananaTwo.Edge, q = e₀ ∨ q = e₁ := fun q ↦ by
    obtain ⟨⟨b, k⟩, rfl⟩ := PaperLib.HarmonicCover.bananaTwo.edge_surjective q
    cases b <;> cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (by
        simpa [PaperLib.HarmonicCover.bananaTwo_rev] using
          PaperLib.HarmonicCover.bananaTwo.edge_rev (false, false))
    · exact Or.inr (by
        simpa [PaperLib.HarmonicCover.bananaTwo_rev] using
          PaperLib.HarmonicCover.bananaTwo.edge_rev (false, true))
  have hlink : ∀ k : Bool,
      PaperLib.HarmonicCover.bananaTwo.toGraph.IsLink
        (PaperLib.HarmonicCover.bananaTwo.edge (false, k))
        (false : PaperLib.HarmonicCover.bananaTwo.V) true :=
    fun k ↦ (PaperLib.HarmonicCover.bananaTwo.toGraph_isLink _ _ _).mpr
      (PaperLib.HarmonicCover.bananaTwo.edgeEnds_edge (false, k) |>.trans rfl)
  have hst : PaperLib.HarmonicCover.bananaTwo.toGraph.spanningTreeSets = {{e₀}, {e₁}} := by
    ext T
    rw [PaperLib.HarmonicCover.bananaTwo.toGraph.mem_spanningTreeSets_iff_connected_and_ncard,
      hVcard]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
      rcases hE_all q with rfl | rfl <;> tauto
    · rcases h with rfl | rfl <;>
        exact ⟨by simp, restrict_singleton_connected_of_two_verts
          (fun b ↦ (Bool.eq_false_or_eq_true b).symm) (hlink _), by simp⟩
  have h01 : ({e₀} : Set PaperLib.HarmonicCover.bananaTwo.Edge) ≠ {e₁} :=
    fun h ↦ he_ne (Set.singleton_eq_singleton_iff.mp h)
  have hcnt : PaperLib.HarmonicCover.bananaTwo.toGraph.spanningTreeCount = 2 := by
    rw [Graph.spanningTreeCount_def, hst, Set.ncard_pair h01]
  rw [natCard_jacobianGroup_eq_spanningTreeCount PaperLib.HarmonicCover.bananaTwo
    PaperLib.HarmonicCover.bananaTwo_connected, hcnt]

private theorem bananaTwoProj_pushforwardJacobian_witness :
    Function.Surjective
        (Hom.IsHarmonic.pushforwardJacobian
          PaperLib.HarmonicCover.isHarmonicCover_bananaTwo.harmonic) ∧
      Nat.card (JacobianGroup segment) = 1 ∧
      Nat.card (JacobianGroup PaperLib.HarmonicCover.bananaTwo) = 2 ∧
      Nat.card
          (Hom.IsHarmonic.pushforwardJacobian
            PaperLib.HarmonicCover.isHarmonicCover_bananaTwo.harmonic).ker = 2 := by
  have hsurj := IsHarmonicCover.pushforwardJacobian_surjective
    PaperLib.HarmonicCover.isHarmonicCover_bananaTwo segment_isTree.connected
  have hmul := IsHarmonicCover.natCard_ker_pushforwardJacobian_mul
    PaperLib.HarmonicCover.isHarmonicCover_bananaTwo PaperLib.HarmonicCover.bananaTwo_connected
  rw [natCard_segment_jacobianGroup, natCard_bananaTwo_jacobianGroup, mul_one] at hmul
  exact ⟨hsurj, natCard_segment_jacobianGroup, natCard_bananaTwo_jacobianGroup, hmul⟩

/-- The induced Jacobian pushforward of `PaperLib.HarmonicCover.bananaTwoProj` is surjective. -/
theorem pushforwardJacobian_bananaTwoProj_surjective :
    Function.Surjective
      (Hom.IsHarmonic.pushforwardJacobian
        PaperLib.HarmonicCover.isHarmonicCover_bananaTwo.harmonic) :=
  bananaTwoProj_pushforwardJacobian_witness.1

/-- The kernel of the Jacobian pushforward of `PaperLib.HarmonicCover.bananaTwoProj` has order
`2`. -/
theorem natCard_ker_pushforwardJacobian_bananaTwoProj :
    Nat.card
      (Hom.IsHarmonic.pushforwardJacobian
        PaperLib.HarmonicCover.isHarmonicCover_bananaTwo.harmonic).ker = 2 :=
  bananaTwoProj_pushforwardJacobian_witness.2.2.2

end Witness

end PaperLib.SerreGraph
