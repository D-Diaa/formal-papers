module

public import PaperLib.RepresentationTheory.LocallyAnalytic.BorelWeil.ParabolicInd

/-!
# Borel--Weil Evaluation Intertwiners and Characteristic-Zero Injectivity for $\mathrm{GL}_2$

For dominant multi-embedding weights $h$ on a finite set $S$, this module constructs the
Borel--Weil evaluation intertwiners and proves characteristic-zero injectivity:

1. **Borel--Weil evaluation intertwiner**: `Representation.borelWeilMap` ($\mathrm{BW}_{S,h} :
   \mathrm{alg}(h_S) \to I^{\mathrm{alg}}_B(\chi^B_{1, h_S})$) and its explicit matrix-entry
   formula `Representation.coe_borelWeilMap_eq_det_mul_eval`.
2. **Smooth-by-algebraic Borel--Weil map**: `Representation.smoothAlgBorelWeilMap` extends
   $\mathrm{BW}_{S,h}$ by pointwise multiplication with locally constant parabolic induction
   functions.
3. **Characteristic-zero injectivity**: `Representation.borelWeilMap_injective` proves that
   $\mathrm{BW}_{S,h}$ is injective whenever $K$ is a field of characteristic zero, $E$ is an
   integral domain, and `emb` is injective on $S$, via linear independence of multiplicative
   characters (`linearIndependent_monoidHom`).

## Main declarations

* `Representation.borelWeilMap`, `Representation.coe_borelWeilMap_eq_det_mul_eval`
* `Representation.smoothAlgBorelWeilMap`
* `Representation.borelWeilMap_injective`
-/

open scoped TensorProduct

public section

namespace Representation

/-! ### Borel--Weil evaluation intertwiners -/

section BorelWeilHelpers

variable {ι K E : Type*} [CommRing K] [CommRing E]

private def bwBasePoint : ι × Fin 2 → E :=
  fun p ↦ if p.2 = 0 then 0 else 1

private theorem eval_gl2MvPolyAlgHom_bwBasePoint (emb : ι → (K →+* E)) (g : GL (Fin 2) K)
    (P : MvPolynomial (ι × Fin 2) E) :
    MvPolynomial.eval bwBasePoint (gl2MvPolyAlgHom emb g P) =
      MvPolynomial.eval (fun p : ι × Fin 2 ↦ emb p.1 (g.val 1 p.2)) P := by
  have hcomp :
      (MvPolynomial.eval (bwBasePoint (ι := ι) (E := E))).comp
        (gl2MvPolyAlgHom emb g).toRingHom =
      MvPolynomial.eval (fun p : ι × Fin 2 ↦ emb p.1 (g.val 1 p.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [gl2MvPolyAlgHom_def]
    · rintro ⟨σ, i⟩
      fin_cases i <;> simp [bwBasePoint, gl2MvPolyAlgHom_X, Fin.sum_univ_two]
  exact RingHom.congr_fun hcomp P

private theorem eval_eq_of_mem_algWeightSubmodule {S : Set ι} {h : (ι → ℤ) × (ι → ℤ)}
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ algWeightSubmodule E S h)
    {v₁ v₂ : ι × Fin 2 → E} (hv : ∀ σ ∈ S, ∀ i : Fin 2, v₁ (σ, i) = v₂ (σ, i)) :
    MvPolynomial.eval v₁ P = MvPolynomial.eval v₂ P := by
  classical
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne := MvPolynomial.mem_support_iff.mp hd
  simp only [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun ⟨σ, i⟩ hp ↦ ?_
  by_cases hσ : σ ∈ S
  · rw [hv σ hσ i]
  · exact False.elim (Finsupp.mem_support_iff.mp hp
      (apply_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd_ne hσ i))

private theorem eval_scale_of_mem_algWeightSubmodule {S : Finset ι} {h : (ι → ℤ) × (ι → ℤ)}
    (hdom : IsDominantWeightOn (↑S : Set ι) h)
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ algWeightSubmodule E (↑S : Set ι) h)
    (u : ι → Eˣ) (v : ι × Fin 2 → E) :
    MvPolynomial.eval (fun p : ι × Fin 2 ↦ (u p.1 : E) * v p) P =
      ((∏ σ ∈ S, u σ ^ (h.1 σ - h.2 σ) : Eˣ) : E) * MvPolynomial.eval v P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne := MvPolynomial.mem_support_iff.mp hd
  simp only [MvPolynomial.eval_monomial]
  have hprod : (d.prod fun p k ↦ ((u p.1 : E) * v p) ^ k) =
      (d.prod fun p k ↦ (u p.1 : E) ^ k) * (d.prod fun p k ↦ v p ^ k) := by
    rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _
  rw [hprod]
  have hu : (d.prod fun p k ↦ (u p.1 : E) ^ k) =
      ((∏ σ ∈ S, u σ ^ (h.1 σ - h.2 σ) : Eˣ) : E) := by
    have hsupp : d.support ⊆ S ×ˢ Finset.univ := by
      rintro ⟨σ, i⟩ hp
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      by_contra hσ
      exact Finsupp.mem_support_iff.mp hp
        (apply_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd_ne hσ i)
    rw [Finsupp.prod_of_support_subset d hsupp _ (fun _ _ ↦ pow_zero _), Finset.prod_product]
    change (∏ σ ∈ S, ∏ y : Fin 2, (u σ : E) ^ d (σ, y)) =
      (Units.coeHom E) (∏ σ ∈ S, u σ ^ (h.1 σ - h.2 σ))
    rw [map_prod]
    refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    rw [Fin.prod_univ_two, ← pow_add,
      degree_eq_of_mem_algWeightSubmodule_of_mem hP hd_ne hσ, Units.coeHom_apply,
      ← Units.val_pow_eq_pow_val]
    congr 1
    have hle : 0 ≤ h.1 σ - h.2 σ :=
      sub_nonneg.mpr ((isDominantWeightOn_iff (↑S : Set ι) h).mp hdom σ hσ)
    rw [← zpow_natCast, Int.toNat_of_nonneg hle]
  rw [hu]
  ring

private theorem bwEval_mem_gl2BorelAlgIndSubmodule (emb : ι → (K →+* E)) (S : Finset ι)
    {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (P : algWeightSubmodule E (↑S : Set ι) h) :
    (fun g : GL (Fin 2) K ↦
      MvPolynomial.eval (fun p : ι × Fin 2 ↦ if p.2 = 0 then (0 : E) else 1)
        (algWeightRep emb S h g P).1) ∈
      algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
        (upperAlgTorusChar emb S h) := by
  rw [mem_algParabolicIndSubmodule_iff]
  intro b g
  change MvPolynomial.eval bwBasePoint (algWeightRep emb S h ((b : GL (Fin 2) K) * g) P).1 =
    (upperAlgTorusChar emb S h (TauCeti.GL2Borel.diag b) : E) *
      MvPolynomial.eval bwBasePoint (algWeightRep emb S h g P).1
  rw [algWeightRep_apply_coe, algWeightRep_apply_coe, MvPolynomial.smul_eval,
    MvPolynomial.smul_eval, eval_gl2MvPolyAlgHom_bwBasePoint, eval_gl2MvPolyAlgHom_bwBasePoint]
  have hrow : (fun p : ι × Fin 2 ↦ emb p.1 (((b : GL (Fin 2) K) * g).val 1 p.2)) =
      fun p : ι × Fin 2 ↦
        (Units.map (emb p.1).toMonoidHom (TauCeti.GL2Borel.diag b).2 : E) *
          emb p.1 (g.val 1 p.2) := by
    ext ⟨σ, j⟩
    change emb σ (((b : GL (Fin 2) K) * g).val 1 j) =
      emb σ (((TauCeti.GL2Borel.diag b).2 : Kˣ) : K) * emb σ (g.val 1 j)
    rw [TauCeti.GL2Borel.diag_snd_val, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.GL2Borel.apply_one_zero b, zero_mul, zero_add, map_mul]
  rw [hrow, eval_scale_of_mem_algWeightSubmodule hdom P.2
    (fun σ ↦ Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2)
    (fun p ↦ emb p.1 (g.val 1 p.2))]
  have hchar :
      (algDetChar emb S h.2 ((b : GL (Fin 2) K) * g) : E) *
          ((∏ σ ∈ S,
            Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^
              (h.1 σ - h.2 σ) : Eˣ) : E) =
        (upperAlgTorusChar emb S h (TauCeti.GL2Borel.diag b) : E) *
          (algDetChar emb S h.2 g : E) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [algDetChar_apply, algDetChar_apply, upperAlgTorusChar_apply,
      map_mul, TauCeti.GL2Borel.det_diag, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [map_mul, map_mul, mul_zpow, mul_zpow]
    calc (Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).1 ^ h.2 σ *
            Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^ h.2 σ *
            Units.map (emb σ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ h.2 σ) *
          Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^ (h.1 σ - h.2 σ)
        = Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).1 ^ h.2 σ *
            (Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^ h.2 σ *
              Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^ (h.1 σ - h.2 σ)) *
            Units.map (emb σ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ h.2 σ := by ac_rfl
      _ = (Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).1 ^ h.2 σ *
            Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^ h.1 σ) *
          Units.map (emb σ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ h.2 σ := by
            rw [← zpow_add, add_sub_cancel]
  calc (algDetChar emb S h.2 ((b : GL (Fin 2) K) * g) : E) *
          (((∏ σ ∈ S,
              Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^
                (h.1 σ - h.2 σ) : Eˣ) : E) *
            MvPolynomial.eval (fun p ↦ emb p.1 (g.val 1 p.2)) P.1)
      = ((algDetChar emb S h.2 ((b : GL (Fin 2) K) * g) : E) *
          ((∏ σ ∈ S,
            Units.map (emb σ).toMonoidHom (TauCeti.GL2Borel.diag b).2 ^
              (h.1 σ - h.2 σ) : Eˣ) : E)) *
          MvPolynomial.eval (fun p ↦ emb p.1 (g.val 1 p.2)) P.1 := by ring
    _ = (upperAlgTorusChar emb S h (TauCeti.GL2Borel.diag b) : E) *
          ((algDetChar emb S h.2 g : E) *
            MvPolynomial.eval (fun p ↦ emb p.1 (g.val 1 p.2)) P.1) := by rw [hchar]; ring

end BorelWeilHelpers

section BorelWeil

variable {ι K E : Type*} [CommRing K] [CommRing E]

/-- The **Borel--Weil evaluation intertwiner**
$\mathrm{BW}_{S, h} : \mathrm{alg}(h_S) \to I^{\mathrm{alg}}_B(\chi^B_{1, h_S})$ for a weight $h$
dominant on $S$, sending $P$ to $g \mapsto (g \cdot P)((0, 1)_{\sigma \in \iota})$. -/
noncomputable def borelWeilMap (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (hdom : IsDominantWeightOn (↑S : Set ι) h) :
    (algWeightRep emb S h).IntertwiningMap
      (gl2BorelAlgInd K (upperAlgTorusChar emb S h)) where
  toLinearMap :=
    { toFun P :=
        ⟨fun g ↦ MvPolynomial.eval (fun p : ι × Fin 2 ↦ if p.2 = 0 then (0 : E) else 1)
            (algWeightRep emb S h g P).1,
          bwEval_mem_gl2BorelAlgIndSubmodule emb S hdom P⟩
      map_add' P Q := Subtype.ext (funext fun g ↦ by
        change MvPolynomial.eval _ (algWeightRep emb S h g (P + Q)).1 = _
        rw [map_add, Submodule.coe_add, map_add]; rfl)
      map_smul' c P := Subtype.ext (funext fun g ↦ by
        change MvPolynomial.eval _ (algWeightRep emb S h g (c • P)).1 = c * _
        rw [LinearMap.map_smul, SetLike.val_smul, MvPolynomial.smul_eval]) }
  isIntertwining' g₀ := LinearMap.ext fun P ↦ Subtype.ext (funext fun g ↦ by
    simp only [LinearMap.comp_apply, coe_gl2BorelAlgInd_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_mul, mul_apply_eq_comp])

@[simp, grind =]
theorem coe_borelWeilMap_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (P : algWeightSubmodule E (↑S : Set ι) h) (g : GL (Fin 2) K) :
    (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g =
      MvPolynomial.eval (fun p : ι × Fin 2 ↦ if p.2 = 0 then (0 : E) else 1)
        (algWeightRep emb S h g P).1 := by
  rfl

/-- Explicit matrix-entry formula for `borelWeilMap`: for $g = \bigl(\begin{smallmatrix} a & b \\
c & d \end{smallmatrix}\bigr) \in \mathrm{GL}_2(K)$,
$\mathrm{BW}_{S, h}(P)(g) = (\prod_{\sigma \in S} \sigma(\det g)^{h_{2,\sigma}})
P((\sigma(c), \sigma(d))_{\sigma \in S}, (0, 1)_{\sigma \notin S})$. -/
theorem coe_borelWeilMap_eq_det_mul_eval [DecidableEq ι] (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (P : algWeightSubmodule E (↑S : Set ι) h) (g : GL (Fin 2) K) :
    (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g =
      ((∏ σ ∈ S,
          Units.map (emb σ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ h.2 σ : Eˣ) : E) *
        MvPolynomial.eval
          (fun p : ι × Fin 2 ↦
            if p.1 ∈ S then emb p.1 (g.val 1 p.2) else if p.2 = 0 then 0 else 1) P.1 := by
  rw [coe_borelWeilMap_apply, algWeightRep_apply_coe, MvPolynomial.smul_eval, algDetChar_apply]
  change _ * MvPolynomial.eval bwBasePoint (gl2MvPolyAlgHom emb g P.1) = _
  rw [eval_gl2MvPolyAlgHom_bwBasePoint]
  congr 1
  exact eval_eq_of_mem_algWeightSubmodule P.2 fun σ hσ _ ↦ by simp [Finset.mem_coe.mp hσ]

end BorelWeil

section SmoothAlgBorelWeilHelper

variable {ι K E : Type*} [CommRing K] [CommRing E] [TopologicalSpace (GL (Fin 2) K)]

private theorem mul_borelWeilMap_mem_gl2BorelAlgIndSubmodule (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (f : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      ((α.comp (MonoidHom.fst Kˣ Kˣ)) * (α.comp (MonoidHom.snd Kˣ Kˣ))))
    (P : algWeightSubmodule E (↑S : Set ι) h) :
    (fun g : GL (Fin 2) K ↦
      (f : GL (Fin 2) K → E) g * (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g) ∈
      algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
        (twistedUpperAlgTorusChar emb S α h) := by
  rw [mem_algParabolicIndSubmodule_iff]
  intro b g
  have hf := (mem_locConstParabolicIndSubmodule_iff.mp f.2).1 b g
  have hbw := mem_algParabolicIndSubmodule_iff.mp (borelWeilMap emb S h hdom P).2 b g
  change (f : GL (Fin 2) K → E) ((b : GL (Fin 2) K) * g) *
      (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) ((b : GL (Fin 2) K) * g) = _
  rw [hf, hbw, twistedUpperAlgTorusChar_apply]
  change ((((α (TauCeti.GL2Borel.diag b).1 * α (TauCeti.GL2Borel.diag b).2 : Eˣ) : E) *
      (f : GL (Fin 2) K → E) g) *
      ((upperAlgTorusChar emb S h (TauCeti.GL2Borel.diag b) : E) *
        (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g)) =
    (((α (TauCeti.GL2Borel.diag b).1 * α (TauCeti.GL2Borel.diag b).2 *
      upperAlgTorusChar emb S h (TauCeti.GL2Borel.diag b) : Eˣ) : E) *
      ((f : GL (Fin 2) K → E) g * (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g))
  simp only [Units.val_mul]
  ring

end SmoothAlgBorelWeilHelper

section SmoothAlgBorelWeil

variable {ι K E : Type*} [CommRing K] [CommRing E]
  [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]

/-- The **smooth-by-algebraic Borel--Weil map**
$I^{\mathrm{sm}}_B((\alpha \circ \mathrm{pr}_1)(\alpha \circ \mathrm{pr}_2)) \otimes_E
\mathrm{alg}(h_S) \to I^{\mathrm{alg}}_B(\chi^B_{\alpha, h_S})$ given by pointwise multiplication
$(f \otimes P)(g) = f(g)\,\mathrm{BW}_{S, h}(P)(g)$. -/
noncomputable def smoothAlgBorelWeilMap (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (hdom : IsDominantWeightOn (↑S : Set ι) h) :
    ((gl2BorelLocConstInd K ((α.comp (MonoidHom.fst Kˣ Kˣ)) * (α.comp (MonoidHom.snd Kˣ Kˣ)))).tprod
      (algWeightRep emb S h)).IntertwiningMap
      (gl2BorelAlgInd K (twistedUpperAlgTorusChar emb S α h)) where
  toLinearMap :=
    _root_.TensorProduct.lift
      { toFun f :=
          { toFun P :=
              ⟨fun g ↦ (f : GL (Fin 2) K → E) g *
                  (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g,
                mul_borelWeilMap_mem_gl2BorelAlgIndSubmodule emb S α hdom f P⟩
            map_add' P₁ P₂ := Subtype.ext (funext fun g ↦ by
              change (f : GL (Fin 2) K → E) g *
                  (borelWeilMap emb S h hdom (P₁ + P₂) : GL (Fin 2) K → E) g = _
              rw [map_add, Submodule.coe_add, Pi.add_apply, mul_add]; rfl)
            map_smul' c P := Subtype.ext (funext fun g ↦ by
              change (f : GL (Fin 2) K → E) g *
                  (borelWeilMap emb S h hdom (c • P) : GL (Fin 2) K → E) g = _
              rw [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]; rfl) }
        map_add' f₁ f₂ := LinearMap.ext fun P ↦ Subtype.ext (funext fun g ↦ by
          change ((f₁ : GL (Fin 2) K → E) g + (f₂ : GL (Fin 2) K → E) g) * _ = _
          rw [add_mul]; rfl)
        map_smul' c f := LinearMap.ext fun P ↦ Subtype.ext (funext fun g ↦ by
          change (c * (f : GL (Fin 2) K → E) g) * _ = _
          rw [mul_assoc]; rfl) }
  isIntertwining' g₀ := by
    apply _root_.TensorProduct.ext'
    intro f P
    refine Subtype.ext (funext fun g ↦ ?_)
    simp only [LinearMap.comp_apply, tprod_apply, _root_.TensorProduct.map_tmul,
      _root_.TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, coe_gl2BorelAlgInd_apply,
      coe_gl2BorelLocConstInd_apply, IntertwiningMap.isIntertwining _ _ (borelWeilMap emb S h hdom)]

@[simp, grind =]
theorem coe_smoothAlgBorelWeilMap_tmul_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (f : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      ((α.comp (MonoidHom.fst Kˣ Kˣ)) * (α.comp (MonoidHom.snd Kˣ Kˣ))))
    (P : algWeightSubmodule E (↑S : Set ι) h) (g : GL (Fin 2) K) :
    (smoothAlgBorelWeilMap emb S α h hdom (f ⊗ₜ[E] P) : GL (Fin 2) K → E) g =
      (f : GL (Fin 2) K → E) g * (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) g := by
  rfl

end SmoothAlgBorelWeil

/-! ### Characteristic-zero injectivity of the Borel--Weil intertwiner -/

section BorelWeilPolyHelpers

variable {E α : Type*} [CommRing E]

private theorem coeff_one_prod_one_add_C_mul_X
    (s : Finset α) (a : α → E) (e : α → ℕ) :
    (∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X) ^ e i).coeff 1 =
      ∑ i ∈ s, (e i : E) * a i := by
  classical
  have h0_lin : ∀ b : E, (1 + Polynomial.C b * Polynomial.X : Polynomial E).coeff 0 = 1 := by
    intro b; simp
  have h1_lin : ∀ b : E, (1 + Polynomial.C b * Polynomial.X : Polynomial E).coeff 1 = b := by
    intro b; simp [Polynomial.coeff_one]
  have h0_pow : ∀ (b : E) (k : ℕ), ((1 + Polynomial.C b * Polynomial.X) ^ k).coeff 0 = 1 := by
    intro b k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        ihk, h0_lin, mul_one]
  have h1_pow : ∀ (b : E) (k : ℕ),
      ((1 + Polynomial.C b * Polynomial.X) ^ k).coeff 1 = (k : E) * b := by
    intro b k
    induction k with
    | zero => simp [Polynomial.coeff_one]
    | succ k ihk =>
      rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0_pow, ihk, h0_lin, h1_lin]
      push_cast; ring
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    have h0_prod : (∏ j ∈ s, (1 + Polynomial.C (a j) * Polynomial.X) ^ e j).coeff 0 = 1 := by
      clear hi ih
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        rw [Finset.prod_insert hj, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, h0_pow, iht, mul_one]
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      h0_pow, h0_prod, h1_pow, ih]
    ring

end BorelWeilPolyHelpers

section BorelWeilEvalHelpers

variable {ι K E : Type*} [CommRing K] [CommRing E]

private def charOfExp (emb : ι → (K →+* E)) (S : Finset ι) (e : ι × Fin 2 →₀ ℕ) : Kˣ →* E where
  toFun x := ∏ σ ∈ S, emb σ (x : K) ^ e (σ, 0)
  map_one' := by simp
  map_mul' _ _ := by simp [mul_pow, Finset.prod_mul_distrib]

private theorem eval_oppUnipotent_eq_sum_charOfExp (emb : ι → (K →+* E)) (S : Finset ι)
    {h : (ι → ℤ) × (ι → ℤ)} {P : MvPolynomial (ι × Fin 2) E}
    (hP : P ∈ algWeightSubmodule E (↑S : Set ι) h) (x : Kˣ) :
    MvPolynomial.eval (fun p : ι × Fin 2 ↦ if p.2 = 0 then emb p.1 (x : K) else 1) P =
      ∑ d ∈ P.support, P.coeff d * charOfExp emb S d x := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.eval_monomial]
  congr 1
  have hsupp : d.support ⊆ S ×ˢ Finset.univ := by
    rintro ⟨σ, i⟩ hp
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    by_contra hσ
    exact Finsupp.mem_support_iff.mp hp
      (apply_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd_ne hσ i)
  rw [Finsupp.prod_of_support_subset d hsupp _ (fun _ _ ↦ pow_zero _), Finset.prod_product]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [Fin.prod_univ_two]
  simp

private theorem det_oppBorelMk_one_one (c : K) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.oppBorelMk (1 : Kˣ) 1 c) = 1 := by
  ext
  simp [Matrix.GeneralLinearGroup.coe_oppBorelMk, Matrix.det_fin_two]

end BorelWeilEvalHelpers

section DedekindHelper

variable {G E α : Type*} [MulOneClass G] [CommRing E] [IsDomain E]

private theorem eq_zero_of_sum_monoidHom_eq_zero
    {s : Finset α} {f : α → (G →* E)} (hf : Set.InjOn f (↑s : Set α)) {c : α → E}
    (hsum : ∀ x : G, ∑ a ∈ s, c a * f a x = 0) :
    ∀ a ∈ s, c a = 0 := by
  have hinj : Function.Injective (fun a : s ↦ f a.1) := fun a b hab ↦
    Subtype.ext (hf a.2 b.2 hab)
  have hli := Fintype.linearIndependent_iff.mp
    ((linearIndependent_monoidHom G E).comp (fun a : s ↦ f a.1) hinj)
  have hzero : ∑ a : s, c a.1 • (f a.1 : G → E) = 0 := by
    ext x
    rw [Finset.sum_apply, Pi.zero_apply, ← hsum x, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  intro a ha
  exact hli (fun b : s ↦ c b.1) hzero ⟨a, ha⟩

end DedekindHelper

section BorelWeilInjectivity

variable {ι K E : Type*} [Field K] [CharZero K] [CommRing E] [IsDomain E]

private theorem charOfExp_eq_imp_apply_zero_eq
    {emb : ι → (K →+* E)} {S : Finset ι} (hinj : Set.InjOn emb (↑S : Set ι))
    {d₁ d₂ : ι × Fin 2 →₀ ℕ} (h : charOfExp emb S d₁ = charOfExp emb S d₂) :
    ∀ σ ∈ S, d₁ (σ, 0) = d₂ (σ, 0) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨σ₀, _⟩
  · intro _ hσ; exact False.elim (Finset.notMem_empty _ hσ)
  let _ : CharZero E := charZero_of_injective_ringHom (emb σ₀).injective
  have hlin : ∀ y : K,
      ∑ σ ∈ S, (d₁ (σ, 0) : E) * emb σ y = ∑ σ ∈ S, (d₂ (σ, 0) : E) * emb σ y := by
    intro y
    let P₁ : Polynomial E := ∏ σ ∈ S, (1 + Polynomial.C (emb σ y) * Polynomial.X) ^ d₁ (σ, 0)
    let P₂ : Polynomial E := ∏ σ ∈ S, (1 + Polynomial.C (emb σ y) * Polynomial.X) ^ d₂ (σ, 0)
    suffices hP : P₁ = P₂ by
      have hc := congrArg (fun q : Polynomial E ↦ q.coeff 1) hP
      simpa only [P₁, P₂, coeff_one_prod_one_add_C_mul_X] using hc
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite ((fun n : ℕ ↦ (n : E)) '' {n : ℕ | 1 + (n : K) * y ≠ 0}) := by
      refine Set.Infinite.image (fun _ _ _ _ hab ↦ Nat.cast_injective hab) ?_
      have hsub : ({n : ℕ | 1 + (n : K) * y = 0} : Set ℕ).Subsingleton := by
        intro a ha b hb
        have hy : y ≠ 0 := by intro rfl; simp at ha
        have hab : (a : K) * y = (b : K) * y :=
          (eq_neg_of_add_eq_zero_right ha).trans (eq_neg_of_add_eq_zero_right hb).symm
        exact Nat.cast_injective (mul_right_cancel₀ hy hab)
      exact hsub.finite.infinite_compl
    refine hinf.mono ?_
    rintro _ ⟨n, hn, rfl⟩
    let u : Kˣ := Units.mk0 (1 + (n : K) * y) hn
    have hu := DFunLike.congr_fun h u
    simp only [Set.mem_ofPred_eq, P₁, P₂, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simpa [charOfExp, u, mul_comm] using hu
  have hinj_hom :
      Set.InjOn (fun σ : ι ↦ (emb σ).toMonoidHom.comp (Units.coeHom K)) (↑S : Set ι) := by
    intro σ₁ h₁ σ₂ h₂ heq
    refine hinj h₁ h₂ (RingHom.ext fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx; simp
    · exact DFunLike.congr_fun heq (Units.mk0 x hx)
  have hdiff : ∀ x : Kˣ,
      ∑ σ ∈ S, ((d₁ (σ, 0) : E) - (d₂ (σ, 0) : E)) *
        ((emb σ).toMonoidHom.comp (Units.coeHom K)) x = 0 := by
    intro x
    change ∑ σ ∈ S, ((d₁ (σ, 0) : E) - (d₂ (σ, 0) : E)) * emb σ (x : K) = 0
    simp only [sub_mul, Finset.sum_sub_distrib, hlin (x : K), sub_self]
  intro σ hσ
  have h0 := eq_zero_of_sum_monoidHom_eq_zero hinj_hom hdiff σ hσ
  have heqE : ((d₁ (σ, 0) : ℤ) : E) = ((d₂ (σ, 0) : ℤ) : E) := by
    simpa using sub_eq_zero.mp h0
  exact Int.ofNat.inj (Int.cast_injective heqE)

private theorem injOn_charOfExp_support {emb : ι → (K →+* E)} {S : Finset ι}
    (hinj : Set.InjOn emb (↑S : Set ι)) {h : (ι → ℤ) × (ι → ℤ)}
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ algWeightSubmodule E (↑S : Set ι) h) :
    Set.InjOn (charOfExp emb S) (↑P.support : Set (ι × Fin 2 →₀ ℕ)) := by
  intro d₁ hd₁ d₂ hd₂ hchar
  have hd₁' := MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hd₁)
  have hd₂' := MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hd₂)
  have h0 := charOfExp_eq_imp_apply_zero_eq hinj hchar
  ext ⟨σ, i⟩
  by_cases hσ : σ ∈ S
  · fin_cases i
    · exact h0 σ hσ
    · have hsum₁ := degree_eq_of_mem_algWeightSubmodule_of_mem hP hd₁' hσ
      have hsum₂ := degree_eq_of_mem_algWeightSubmodule_of_mem hP hd₂' hσ
      have h0σ := h0 σ hσ
      simp only [Fin.mk_one]
      omega
  · rw [apply_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd₁' hσ i,
      apply_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd₂' hσ i]

/-- **Characteristic-zero injectivity of the Borel--Weil intertwiner**: if $K$ is a field of
characteristic zero, $E$ is an integral domain, $h$ is dominant on $S$, and $\mathrm{emb}$ is
injective on $S$, then $\mathrm{BW}_{S, h} : \mathrm{alg}(h_S) \to I^{\mathrm{alg}}_B(\chi^B_{1,
h_S})$ is injective. -/
theorem borelWeilMap_injective {emb : ι → (K →+* E)} {S : Finset ι}
    {h : (ι → ℤ) × (ι → ℤ)} (hdom : IsDominantWeightOn (↑S : Set ι) h)
    (hinj : Set.InjOn emb (↑S : Set ι)) :
    Function.Injective (borelWeilMap emb S h hdom) := by
  change Function.Injective (borelWeilMap emb S h hdom).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro P hker
  have hbw : borelWeilMap emb S h hdom P = 0 := hker
  have heval : ∀ x : Kˣ, ∑ d ∈ P.1.support, P.1.coeff d * charOfExp emb S d x = 0 := by
    intro x
    let nx : GL (Fin 2) K := Matrix.GeneralLinearGroup.oppBorelMk 1 1 (x : K)
    have hnx : (borelWeilMap emb S h hdom P : GL (Fin 2) K → E) nx = 0 :=
      congrFun (congrArg Subtype.val hbw) nx
    rw [coe_borelWeilMap_apply, algWeightRep_apply_coe, MvPolynomial.smul_eval] at hnx
    change (algDetChar emb S h.2 nx : E) *
        MvPolynomial.eval bwBasePoint (gl2MvPolyAlgHom emb nx P.1) = 0 at hnx
    have hdet1 : algDetChar emb S h.2 nx = 1 := by
      rw [algDetChar_apply, det_oppBorelMk_one_one]; simp
    rw [hdet1, Units.val_one, one_mul, eval_gl2MvPolyAlgHom_bwBasePoint] at hnx
    have hfun : (fun p : ι × Fin 2 ↦ emb p.1 (nx.val 1 p.2)) =
        fun p : ι × Fin 2 ↦ if p.2 = 0 then emb p.1 (x : K) else 1 := by
      ext ⟨σ, j⟩; fin_cases j <;> simp [nx]
    rw [hfun, eval_oppUnipotent_eq_sum_charOfExp emb S P.2 x] at hnx
    exact hnx
  have hcoeff := eq_zero_of_sum_monoidHom_eq_zero (injOn_charOfExp_support hinj P.2) heval
  apply Subtype.ext
  rw [Submodule.coe_zero]
  ext d
  change P.1.coeff d = 0
  by_contra hd
  exact hd (hcoeff d (MvPolynomial.mem_support_iff.mpr hd))

end BorelWeilInjectivity

end Representation
