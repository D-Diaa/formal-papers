module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.PslTwoConjugacy

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Classification of Simple Yetter–Drinfeld Nichols Algebras over $\mathrm{PSL}_2(q)$

Pure-proof under standard Lean axioms of the Freyre–Graña–Vendramin classification theorem for
finite-dimensional simple
Yetter–Drinfeld Nichols algebras over $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ ($p^m \ge 4$):

1. **Odd-$q$ involution collapse**: for $\mathrm{char}\,F \neq 2$ and $\mathrm{tr}(g) = 0$,
   an explicit cyclic permutation of three commuting involutions in $\mathrm{PSL}_2(F)$ yields a
   $3$-cycle diagonal braiding with $\zeta = -1$.
2. **Characteristic-$2$ collapse**: non-unipotent elements are real of odd order, while unipotent
   elements produce a Cayley graph of minimum degree $\ge 2$ and a chordless cycle at $\zeta = -1$.
3. **Odd-characteristic unipotent collapse**: eliminated via real odd order when $-1$ is a square,
   via rank-$2$ affine $A_1^{(1)}$ or a chordless cycle on squares when $p = 3$, and via the
   star-connected zero-self-braiding obstruction on prime-subfield squares when $p \ge 7$.
4. **Main classification theorem**: `NicholsAlgebra.psl2_simple_yd_nichols_classification_proof`.

## Main declarations

- `NicholsAlgebra.psl2_simple_yd_nichols_classification_proof`: complete proof in Lean with standard
  axioms of
  `NicholsAlgebra.psl2_simple_yd_nichols_classification`.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

universe u

/-! ### 1. Odd-Characteristic Involution Collapse -/

section OddInvolutionCollapse

private lemma not_finite_psl2_of_trace_zero_odd {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1)
    (ht0 : g.1 0 0 + g.1 1 1 = 0)
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({(QuotientGroup.mk g :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
        (QuotientGroup.mk g) ρ)) := by
  obtain ⟨P, hP⟩ := exists_gl2_conj_companion hg
  rw [ht0] at hP
  let x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk (companionSL2 0)
  have heq : gl2ConjPSL2 P (QuotientGroup.mk g) = x := by rw [gl2ConjPSL2_mk, hP]
  refine not_finite_inducedYD_of_mulEquiv_eq (gl2ConjPSL2 P) heq hirr fun ρ' hirr' hfin' ↦ ?_
  obtain ⟨y, z, gP, hx2, hy2, hxy, hyx, hgx, hgy, hgz, hxy_ne, hyz_ne, hxz_ne⟩ :=
    exists_odd_involution_cycle_witness h2
  have hconj_gx : conjAct gP x = y := by rw [conjAct_apply, hgx, mul_inv_cancel_right]
  have hconj_gy : conjAct gP y = z := by rw [conjAct_apply, hgy, mul_inv_cancel_right]
  let xC : Subgroup.centralizer ({x} : Set _) :=
    ⟨x, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by subst h; rfl⟩
  let yC : Subgroup.centralizer ({x} : Set _) :=
    ⟨y, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by subst h; exact hxy.trans hyx.symm⟩
  have hxC_comm : ∀ c : Subgroup.centralizer ({x} : Set _), xC * c = c * xC := fun c ↦
    Subtype.ext (Subgroup.mem_centralizer_iff.mp c.2 x rfl)
  obtain ⟨lam, hlam⟩ := exists_scalar_of_isIrreducibleCentralizerRep_of_comm hirr' xC hxC_comm
  have _ : Nontrivial W := hirr'.1
  obtain ⟨eps, heps⟩ := Module.End.exists_eigenvalue (ρ' yC).toLinearMap
  obtain ⟨w, hw_eig, hw0⟩ := heps.exists_hasEigenvector
  have hwy : ρ' yC w = eps • w := by simpa [Module.End.mem_eigenspace_iff] using hw_eig
  have hwx : ρ' xC w = lam • w := hlam w
  have hlam2 : lam ^ 2 = 1 := by
    have h1 : (ρ' (xC * xC)) w = w := by
      rw [show xC * xC = 1 from Subtype.ext hx2, map_one]; rfl
    rw [map_mul, mul_apply_eq_comp, hwx, map_smul, hwx, smul_smul, ← sq] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right
      hw0)
  have heps2 : eps ^ 2 = 1 := by
    have h1 : (ρ' (yC * yC)) w = w := by
      rw [show yC * yC = 1 from Subtype.ext hy2, map_one]; rfl
    rw [map_mul, mul_apply_eq_comp, hwy, map_smul, hwy, smul_smul, ← sq] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right
      hw0)
  have heps0 : eps ≠ 0 := fun h0 ↦ by simp [h0] at heps2
  let x₀ : conjClass (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) x := ⟨x, self_mem_conjClass x⟩
  let v₀ := InducedYDModule.single ρ' x₀ w
  have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K _ _ x :=
    InducedYDModule.single_mem_weightSpace x₀ w
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hw0 (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
  have hxv₀ : MonoidAlgebra.single x (1 : K) • v₀ = lam • v₀ := by
    change MonoidAlgebra.single xC.1 (1 : K) • v₀ = lam • v₀
    rw [single_centralizer_smul_single, hwx]
    exact (InducedYDModule.lsingle ρ' _).map_smul lam w
  have hlam_ne1 : lam ≠ 1 := fun h1 ↦
    not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne (by
      rw [yd_braid_of_smul hv₀_wt hxv₀, h1, one_smul]) hfin'
  have hlam_neg : lam = -1 := (sq_eq_one_iff.mp hlam2).resolve_left hlam_ne1
  rw [hlam_neg] at hxv₀
  have hyv₀ : MonoidAlgebra.single y (1 : K) • v₀ = eps • v₀ := by
    change MonoidAlgebra.single yC.1 (1 : K) • v₀ = eps • v₀
    rw [single_centralizer_smul_single, hwy]
    exact (InducedYDModule.lsingle ρ' _).map_smul eps w
  have hzv₀ : MonoidAlgebra.single z (1 : K) • v₀ = (-eps) • v₀ := by
    rw [← hxy, ← yd_single_mul_smul, hyv₀, single_one_smul_smul, hxv₀, smul_smul]
    congr 1; ring
  let v₁ := MonoidAlgebra.single gP (1 : K) • v₀
  let v₂ := MonoidAlgebra.single (gP * gP) (1 : K) • v₀
  have hv₁_wt : v₁ ∈ TauCeti.Comodule.weightSpace K _ _ y := by
    have h := ydAct_mem_weightSpace gP x hv₀_wt; rwa [hconj_gx] at h
  have hv₂_wt : v₂ ∈ TauCeti.Comodule.weightSpace K _ _ z := by
    have h := ydAct_mem_weightSpace (gP * gP) x hv₀_wt
    rw [conjAct_mul_left, hconj_gx, hconj_gy] at h; exact h
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₀_ne ((ydActEquiv K _ _ gP).injective (by simpa using h0))
  have hv₂_ne : v₂ ≠ 0 :=
    fun h0 ↦ hv₀_ne ((ydActEquiv K _ _ (gP * gP)).injective (by simpa using h0))
  let wt : Fin 3 → Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := ![x, y, z]
  let v : Fin 3 → InducedYDModule K _ x ρ' := ![v₀, v₁, v₂]
  have hwt_inj : Function.Injective wt := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy_ne
    · exact absurd hij hxz_ne
    · exact absurd hij.symm hxy_ne
    · rfl
    · exact absurd hij hyz_ne
    · exact absurd hij.symm hxz_ne
    · exact absurd hij.symm hyz_ne
    · rfl
  have hli : LinearIndependent K v := linearIndependent_of_mem_weightSpace_injective hwt_inj
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
  have hact1 : ∀ a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F, ∀ r : K,
      a * gP = gP * b → MonoidAlgebra.single b (1 : K) • v₀ = r • v₀ →
      MonoidAlgebra.single a (1 : K) • v₁ = r • v₁ := fun a b r hab' hb ↦ by
    dsimp only [v₁]
    rw [yd_single_mul_smul, hab', ← yd_single_mul_smul, hb, single_one_smul_smul]
  have hact2 : ∀ a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F, ∀ r : K,
      a * (gP * gP) = (gP * gP) * b → MonoidAlgebra.single b (1 : K) • v₀ = r • v₀ →
      MonoidAlgebra.single a (1 : K) • v₂ = r • v₂ := fun a b r hab' hb ↦ by
    dsimp only [v₂]
    rw [yd_single_mul_smul, hab', ← yd_single_mul_smul, hb, single_one_smul_smul]
  have hx_g2 : x * (gP * gP) = (gP * gP) * y := by
    calc x * (gP * gP) = (x * gP) * gP := by rw [mul_assoc]
      _ = (gP * z) * gP := by rw [hgz]
      _ = gP * (z * gP) := by rw [mul_assoc]
      _ = gP * (gP * y) := by rw [hgy]
      _ = (gP * gP) * y := by rw [mul_assoc]
  have hy_g2 : y * (gP * gP) = (gP * gP) * z := by
    calc y * (gP * gP) = (y * gP) * gP := by rw [mul_assoc]
      _ = (gP * x) * gP := by rw [hgx]
      _ = gP * (x * gP) := by rw [mul_assoc]
      _ = gP * (gP * z) := by rw [hgz]
      _ = (gP * gP) * z := by rw [mul_assoc]
  have hz_g2 : z * (gP * gP) = (gP * gP) * x := by
    calc z * (gP * gP) = (z * gP) * gP := by rw [mul_assoc]
      _ = (gP * y) * gP := by rw [hgy]
      _ = gP * (y * gP) := by rw [mul_assoc]
      _ = gP * (gP * x) := by rw [hgx]
      _ = (gP * gP) * x := by rw [mul_assoc]
  let q : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => -eps | 0, 2 => eps
    | 1, 0 => eps | 1, 1 => -1 | 1, 2 => -eps
    | 2, 0 => -eps | 2, 1 => eps | 2, 2 => -1
  have hbraid : ∀ i j : Fin 3,
      BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = q i j • (v j ⊗ₜ[K] v i) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [v, q, Matrix.of_apply]
    · exact yd_braid_of_smul hv₀_wt hxv₀
    · exact yd_braid_of_smul hv₀_wt (hact1 x z (-eps) hgz.symm hzv₀)
    · exact yd_braid_of_smul hv₀_wt (hact2 x y eps hx_g2 hyv₀)
    · exact yd_braid_of_smul hv₁_wt hyv₀
    · exact yd_braid_of_smul hv₁_wt (hact1 y x (-1) hgx.symm hxv₀)
    · exact yd_braid_of_smul hv₁_wt (hact2 y z (-eps) hy_g2 hzv₀)
    · exact yd_braid_of_smul hv₂_wt hzv₀
    · exact yd_braid_of_smul hv₂_wt (hact1 z y eps hgy.symm hyv₀)
    · exact yd_braid_of_smul hv₂_wt (hact2 z x (-1) hz_g2 hxv₀)
  exact not_finite_braidedNicholsAlgebra_of_cycle_braiding (k := 3) le_rfl hli q (ζ := -1)
    (neg_ne_zero.mpr one_ne_zero)
    (fun h ↦ two_ne_zero (α := K) (by linear_combination -h))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [q, heps0])
    hbraid
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
      all_goals
        simp only [q, Matrix.of_apply, inv_neg, inv_one, Nat.reduceAdd, Nat.reduceSub,
          true_or, or_true, and_self, ↓reduceIte]
        linear_combination -heps2)
    hfin'

end OddInvolutionCollapse

/-! ### 2. Characteristic-2 Collapse -/

section EvenCharCollapse

private lemma char_two_isSquare_units {F : Type*} [Field F] [Finite F] (h2 : (2 : F) = 0)
    (u : Fˣ) : IsSquare u := by
  have hsq_inj : Function.Injective (fun x : Fˣ ↦ x ^ 2) := fun x y hxy ↦ by
    apply Units.ext
    have h0 : (x.1 - y.1) ^ 2 = 0 := by
      have hxy' : x.1 ^ 2 = y.1 ^ 2 := by simpa using congrArg Units.val hxy
      linear_combination hxy' + (y.1 ^ 2 - x.1 * y.1) * h2
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hsq_inj u
  exact ⟨x, by rw [← sq]; exact hx.symm⟩

private lemma not_finite_psl2_char_two_unipotent {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (h4 : 4 ≤ Fintype.card F)
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({uElem (1 : F)} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (uElem (1 : F)) ρ)) := by
  classical
  intro hfin
  obtain ⟨χ, v₀, hv₀_wt, hv₀_ne, hact, hχ0, hχadd, hχne0, hχ1⟩ := exists_uElem_character hirr hfin
  have hadd_self : ∀ a : F, a + a = 0 := fun a ↦ by linear_combination a * h2
  have hχsq : ∀ a : F, χ a ^ 2 = 1 := fun a ↦ by
    rw [sq, ← hχadd, hadd_self, hχ0]
  have hχ1_neg : χ 1 = -1 := (sq_eq_one_iff.mp (hχsq 1)).resolve_left hχ1
  have hχ_cases : ∀ a : F, χ a = 1 ∨ χ a = -1 := fun a ↦ sq_eq_one_iff.mp (hχsq a)
  let E : Finset Fˣ := Finset.univ.filter fun c : Fˣ ↦ c ≠ 1 ∧ χ (c.1 + (c⁻¹).1) = -1
  have hE_nonempty : E.Nonempty := by
    by_contra hE_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    let H : Finset F := Finset.univ.filter fun a : F ↦ χ a = 1
    let Hc : Finset F := Finset.univ.filter fun a : F ↦ χ a ≠ 1
    have hH_add1 : H.image (fun a : F ↦ a + 1) = Hc := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H, Hc]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [hχadd, ha, one_mul, hχ1_neg]
        intro hneg
        exact two_ne_zero (α := K) (by linear_combination -hneg)
      · intro hb
        have hbn : χ b = -1 := (hχ_cases b).resolve_left hb
        refine ⟨b + 1, ?_, by linear_combination h2⟩
        rw [hχadd, hbn, hχ1_neg]; ring
    have hHc_card : Hc.card = H.card := by
      rw [← hH_add1]
      exact Finset.card_image_of_injective H fun a b hab ↦ by linear_combination hab
    have hcardF_H : Fintype.card F = 2 * H.card := by
      have hdisj : Disjoint H Hc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : H ∪ Hc = Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, H, Hc]
        exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
      have htot : H.card + Hc.card = Fintype.card F := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      omega
    let Wset : Finset F := Finset.univ.image fun z : F ↦ z ^ 2 + z
    have hW_fib : ∀ w ∈ Wset, (Finset.univ.filter fun z : F ↦ z ^ 2 + z = w).card = 2 := by
      intro w hw
      obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hw
      have hset : Finset.univ.filter (fun z : F ↦ z ^ 2 + z = z₀ ^ 2 + z₀) = {z₀, z₀ + 1} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          have hfac : (z - z₀) * (z - (z₀ + 1)) = 0 := by
            linear_combination hz + (z₀ ^ 2 - z * z₀ - z + z₀) * h2
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (sub_eq_zero.mp h2')
        · rintro (rfl | rfl)
          · rfl
          · linear_combination z₀ * h2 + h2
      rw [hset, Finset.card_pair (fun h ↦ one_ne_zero (α := F) (by linear_combination -h))]
    have hcardF_W : Fintype.card F = 2 * Wset.card := by
      have hsum : Fintype.card F =
          ∑ w ∈ Wset, (Finset.univ.filter fun z : F ↦ z ^ 2 + z = w).card := by
        simpa [Wset] using Finset.card_eq_sum_card_fiberwise
          (f := fun z : F ↦ z ^ 2 + z) (s := Finset.univ) (t := Wset)
          (fun z _ ↦ Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩)
      rw [hsum, Finset.sum_congr rfl hW_fib, Finset.sum_const, smul_eq_mul, mul_comm]
    have h0H : (0 : F) ∈ H := by simp [H, hχ0]
    have h0W : (0 : F) ∈ Wset := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
    let T : Finset F := (Finset.univ.erase (1 : Fˣ)).image fun c : Fˣ ↦ c.1 + (c⁻¹).1
    have hT_eq_Winv : T = (Wset.erase 0).image Inv.inv := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and, Wset]
      constructor
      · rintro ⟨c, hc1, rfl⟩
        have hc1' : c.1 + 1 ≠ 0 :=
          fun h0 ↦ hc1 (Units.ext (by rw [Units.val_one]; linear_combination h0 - h2))
        have hcc : c.1 + (c⁻¹).1 ≠ 0 := by
          intro h0
          have hsq1 : (c.1 + 1) ^ 2 = 0 := by
            have := congrArg (· * c.1) h0
            simp only [add_mul, Units.inv_mul, zero_mul] at this
            linear_combination this + c.1 * h2
          exact hc1' (sq_eq_zero_iff.mp hsq1)
        refine ⟨(c.1 + (c⁻¹).1)⁻¹, ⟨inv_ne_zero hcc, c.1 / (c.1 + 1), ?_⟩, inv_inv _⟩
        have hprod : ((c.1 / (c.1 + 1)) ^ 2 + c.1 / (c.1 + 1)) * (c.1 + (c⁻¹).1) = 1 := by
          have hc0 : c.1 ≠ 0 := c.ne_zero
          have hinv : (c⁻¹).1 = c.1⁻¹ := Units.val_inv_eq_inv_val c
          rw [hinv]
          field_simp [hc0, hc1']
          linear_combination c.1 ^ 3 * h2
        exact eq_inv_of_mul_eq_one_left hprod
      · rintro ⟨w, ⟨hw0, z, rfl⟩, rfl⟩
        have hz0 : z ≠ 0 := fun h0 ↦ hw0 (by rw [h0]; ring)
        have hz1 : z + 1 ≠ 0 := fun h0 ↦ hw0 (by linear_combination z * h0)
        let c : Fˣ := Units.mk0 (z / (z + 1)) (div_ne_zero hz0 hz1)
        have hc1 : c ≠ 1 := fun h1 ↦ by
          have hval : z / (z + 1) = 1 := congrArg Units.val h1
          have := (div_eq_one_iff_eq hz1).mp hval
          exact one_ne_zero (α := F) (by linear_combination -this)
        refine ⟨c, hc1, ?_⟩
        have hinv : (c⁻¹).1 = (z + 1) / z := by
          change (z / (z + 1))⁻¹ = (z + 1) / z
          rw [inv_div]
        change z / (z + 1) + (c⁻¹).1 = (z ^ 2 + z)⁻¹
        rw [hinv]
        apply eq_inv_of_mul_eq_one_left
        field_simp [hz0, hz1]
        linear_combination (z ^ 2 + z) * h2
    have hT_sub_H : T ⊆ H.erase 0 := by
      intro x hx
      obtain ⟨c, hc1, rfl⟩ := Finset.mem_image.mp hx
      have hc1' : c ≠ 1 := (Finset.mem_erase.mp hc1).1
      have hcc0 : c.1 + (c⁻¹).1 ≠ 0 := by
        intro h0
        have hsq1 : (c.1 + 1) ^ 2 = 0 := by
          have := congrArg (· * c.1) h0
          simp only [add_mul, Units.inv_mul, zero_mul] at this
          linear_combination this + c.1 * h2
        exact hc1' (Units.ext (by
          rw [Units.val_one]; linear_combination sq_eq_zero_iff.mp hsq1 - h2))
      have hnotE : c ∉ E := by rw [hE_empty]; exact Finset.notMem_empty c
      have hχne_neg : χ (c.1 + (c⁻¹).1) ≠ -1 := fun hneg ↦
        hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc1', hneg⟩)
      have hχeq1 : χ (c.1 + (c⁻¹).1) = 1 := (hχ_cases _).resolve_right hχne_neg
      exact Finset.mem_erase.mpr ⟨hcc0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχeq1⟩⟩
    have hT_card : T.card = (H.erase 0).card := by
      rw [hT_eq_Winv, Finset.card_image_of_injective _ inv_injective,
        Finset.card_erase_of_mem h0W, Finset.card_erase_of_mem h0H]
      omega
    have hT_eq_H : T = H.erase 0 := Finset.eq_of_subset_of_card_le hT_sub_H (le_of_eq hT_card.symm)
    have hW_add : ∀ x ∈ Wset, ∀ y ∈ Wset, x + y ∈ Wset := by
      intro x hx y hy
      obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨z₁ + z₂, Finset.mem_univ _, by
        linear_combination z₁ * z₂ * h2⟩
    have hW_sq_sub : (Wset.erase 0).image (fun x : F ↦ x ^ 2) ⊆ Wset.erase 0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy0, hyW⟩ := Finset.mem_erase.mp hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hyW
      refine Finset.mem_erase.mpr
        ⟨pow_ne_zero 2 hy0, Finset.mem_image.mpr ⟨z ^ 2, Finset.mem_univ _, ?_⟩⟩
      linear_combination -(z ^ 3) * h2
    have hsq_injF : Function.Injective (fun x : F ↦ x ^ 2) := fun x y hxy ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hxy + (y ^ 2 - x * y) * h2))
    have hW_sq_eq : (Wset.erase 0).image (fun x : F ↦ x ^ 2) = Wset.erase 0 :=
      Finset.eq_of_subset_of_card_le hW_sq_sub
        (le_of_eq (Finset.card_image_of_injective _ hsq_injF).symm)
    have hW_pos : 0 < (Wset.erase 0).card := by
      rw [Finset.card_erase_of_mem h0W]; omega
    obtain ⟨c, hcW⟩ := Finset.card_pos.mp hW_pos
    have h1W : (1 : F) ∈ Wset.erase 0 := by
      by_cases hc1 : c = 1
      · rwa [← hc1]
      · have hcW' : c ∈ (Wset.erase 0).image (fun x : F ↦ x ^ 2) := by rwa [hW_sq_eq]
        obtain ⟨d, hdW, hd2⟩ := Finset.mem_image.mp hcW'
        obtain ⟨hc0, hcW0⟩ := Finset.mem_erase.mp hcW
        obtain ⟨hd0, hdW0⟩ := Finset.mem_erase.mp hdW
        have hd1 : d ≠ 1 := fun h1 ↦ hc1 (by rw [← hd2, h1, one_pow])
        have h1d0 : 1 + d ≠ 0 := fun h0 ↦ hd1 (by linear_combination h0 - h2)
        let a : F := d + c
        have ha0 : a ≠ 0 := fun h0 ↦ by
          have : d * (1 + d) = 0 := by dsimp only [a] at h0; linear_combination h0 + hd2
          exact (mul_eq_zero.mp this).elim hd0 h1d0
        have haW : a ∈ Wset.erase 0 := Finset.mem_erase.mpr ⟨ha0, hW_add d hdW0 c hcW0⟩
        have ha_inv_H : a⁻¹ ∈ H :=
          (Finset.mem_erase.mp (hT_eq_H ▸ hT_eq_Winv ▸
            Finset.mem_image.mpr ⟨a, haW, rfl⟩)).2
        have hd_inv_H : d⁻¹ ∈ H :=
          (Finset.mem_erase.mp (hT_eq_H ▸ hT_eq_Winv ▸
            Finset.mem_image.mpr ⟨d, hdW, rfl⟩)).2
        have hsum_eq : a⁻¹ + d⁻¹ = (1 + d)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          have ha_fac : a = d * (1 + d) := by dsimp only [a]; linear_combination -hd2
          field_simp [ha0, hd0]
          rw [ha_fac]
          linear_combination (d * (1 + d)) * h2
        have hinv_mem : (1 + d)⁻¹ ∈ H.erase 0 := by
          rw [← hsum_eq]
          refine Finset.mem_erase.mpr ⟨by rw [hsum_eq]; exact inv_ne_zero h1d0, ?_⟩
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at ha_inv_H hd_inv_H ⊢
          rw [hχadd, ha_inv_H, hd_inv_H, mul_one]
        rw [← hT_eq_H, hT_eq_Winv] at hinv_mem
        obtain ⟨w, hwW, hw_inv⟩ := Finset.mem_image.mp hinv_mem
        have h1dW : 1 + d ∈ Wset := by
          have : w = 1 + d := inv_injective hw_inv
          rw [← this]
          exact (Finset.mem_erase.mp hwW).2
        have h1W0 : (1 : F) ∈ Wset := by
          have hsum := hW_add (1 + d) h1dW d hdW0
          rwa [show (1 + d) + d = 1 by linear_combination d * h2] at hsum
        exact Finset.mem_erase.mpr ⟨one_ne_zero, h1W0⟩
    have h1H : (1 : F) ∈ H := (Finset.mem_erase.mp (hT_eq_H ▸ hT_eq_Winv ▸
      Finset.mem_image.mpr ⟨1, h1W, inv_one⟩)).2
    have hχ1_eq : χ 1 = 1 := (Finset.mem_filter.mp h1H).2
    exact hχ1 hχ1_eq
  obtain ⟨c₀, hc₀⟩ := hE_nonempty
  obtain ⟨hc₀1, hc₀_χ⟩ := (Finset.mem_filter.mp hc₀).2
  have hc₀_inv_mem : c₀⁻¹ ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_one.mpr hc₀1, ?_⟩
    simpa [add_comm] using hc₀_χ
  have hc₀_ne_inv : c₀ ≠ c₀⁻¹ := fun h ↦ by
    have hsq : c₀.1 ^ 2 = 1 := by
      have h1 : c₀ * c₀ = 1 := by nth_rw 2 [h]; exact mul_inv_cancel c₀
      simpa [sq] using congrArg Units.val h1
    have h0 : (c₀.1 - 1) ^ 2 = 0 := by linear_combination hsq + (1 - c₀.1) * h2
    exact hc₀1 (Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)))
  have hE_ge2 : 2 ≤ E.card := by
    have hsub : ({c₀, c₀⁻¹} : Finset Fˣ) ⊆ E := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [Finset.card_pair hc₀_ne_inv] using Finset.card_le_card hsub
  let adj : Fˣ → Fˣ → Prop := fun u v ↦ u * v⁻¹ ∈ E
  have hirr_g : ∀ u : Fˣ, ¬ adj u u := fun u h ↦ by
    simp only [adj, mul_inv_cancel, E, Finset.mem_filter] at h
    exact h.2.1 rfl
  have hsym_g : ∀ u v : Fˣ, adj u v → adj v u := fun u v h ↦ by
    have hmem := (Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h1; exact hmem.1 (by rw [← inv_inv (u * v⁻¹), mul_inv_rev, inv_inv, h1, inv_one])
    · have : (v * u⁻¹).1 + ((v * u⁻¹)⁻¹).1 = (u * v⁻¹).1 + ((u * v⁻¹)⁻¹).1 := by
        simp [mul_inv_rev, add_comm]
      rw [this]; exact hmem.2
  have hdeg_g : ∀ u : Fˣ, 2 ≤ (Finset.univ.filter (adj u)).card := fun u ↦ by
    have hbij : E.image (fun c : Fˣ ↦ c⁻¹ * u) = Finset.univ.filter (adj u) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, adj]
      constructor
      · rintro ⟨c, hc, rfl⟩
        have : u * (c⁻¹ * u)⁻¹ = c := by group
        rwa [this]
      · intro hv
        refine ⟨u * v⁻¹, hv, ?_⟩
        group
    rw [← hbij, Finset.card_image_of_injective E fun a b hab ↦
      inv_injective (mul_right_cancel hab)]
    exact hE_ge2
  obtain ⟨k, hk3, f, hf_cycle⟩ := exists_chordless_cycle_of_two_le_deg adj hirr_g hsym_g hdeg_g
  obtain ⟨v, hli, hbraid⟩ := exists_uElem_square_braided_family hv₀_wt hv₀_ne hact f.injective
    (fun i ↦ char_two_isSquare_units h2 (f i))
  let q : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ χ ((f i).1 * (f j)⁻¹.1)
  exact not_finite_braidedNicholsAlgebra_of_cycle_braiding hk3 hli q (ζ := -1)
    (neg_ne_zero.mpr one_ne_zero)
    (fun h ↦ two_ne_zero (α := K) (by linear_combination -h))
    (fun i j ↦ hχne0 _)
    (fun i j ↦ hbraid i j)
    (fun i ↦ by
      simp only [q, Matrix.of_apply, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ (f i).ne_zero, hχ1_neg])
    (fun i j hij ↦ by
      simp only [q, Matrix.of_apply, inv_neg, inv_one, ← hχadd]
      have hne : f i * (f j)⁻¹ ≠ 1 := fun h1 ↦
        ne_of_lt hij (f.injective (mul_inv_eq_one.mp h1))
      have hval : (f i).1 * (f j)⁻¹.1 + (f j).1 * (f i)⁻¹.1 =
          (f i * (f j)⁻¹).1 + ((f i * (f j)⁻¹)⁻¹).1 := by
        simp [mul_inv_rev]
      rw [hval]
      split_ifs with hedge
      · have hadj : adj (f i) (f j) := (hf_cycle i j hij).mpr hedge
        exact (Finset.mem_filter.mp hadj).2.2
      · have hnadj : ¬ adj (f i) (f j) := fun h ↦ hedge ((hf_cycle i j hij).mp h)
        exact (hχ_cases _).resolve_right fun hneg ↦
          hnadj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hneg⟩))
    hfin

private lemma not_finite_psl2_char_two {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (h4 : 4 ≤ Fintype.card F)
    {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F} (hx : x ≠ 1)
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({x} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) x ρ)) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases ht : g.1 0 0 + g.1 1 1 = 0
  · have ht2 : g.1 0 0 + g.1 1 1 = 2 := by rw [ht, h2]
    obtain ⟨P, hP⟩ := exists_gl2_conj_uMat_one_of_trace_eq_two hx ht2
    have heq : gl2ConjPSL2 P (QuotientGroup.mk g) = uElem (1 : F) := by rw [gl2ConjPSL2_mk, hP]; rfl
    exact not_finite_inducedYD_of_mulEquiv_eq (gl2ConjPSL2 P) heq hirr fun _ hirr' ↦
      not_finite_psl2_char_two_unipotent h2 h4 hirr'
  · have hreal := isReal_psl2_of_two_eq_zero h2 hx
    have hodd : Odd (orderOf (QuotientGroup.mk g :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) := by
      by_contra hnot_odd
      have heven : Even (orderOf (QuotientGroup.mk g :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) := Nat.not_odd_iff_even.mp hnot_odd
      obtain ⟨r, hr⟩ := heven
      have hord_pos : 0 < orderOf (QuotientGroup.mk g :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := orderOf_pos _
      have hr_pos : 0 < r := by omega
      have hr_lt : r < orderOf (QuotientGroup.mk g :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by omega
      let y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := (QuotientGroup.mk g) ^ r
      have hy1 : y ≠ 1 := pow_ne_one_of_lt_orderOf hr_pos.ne' hr_lt
      have hy2 : y ^ 2 = 1 := by
        dsimp only [y]
        rw [← pow_mul, show r * 2 = r + r by omega, ← hr, pow_orderOf_eq_one]
      obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective y
      have hh_sq : h ^ 2 = 1 := by
        have h1 : (QuotientGroup.mk (h ^ 2) :
            Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = 1 := by
          rw [QuotientGroup.mk_pow, hh, hy2]
        rw [QuotientGroup.eq_one_iff,
          Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
        rcases h1 with hpos | hneg
        · exact hpos
        · rw [hneg]
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [show (-1 : F) = 1 by linear_combination -h2]
      have htr_h : h.1 0 0 + h.1 1 1 = 0 := by
        have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 :=
          Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one h
        have hch : h.1 ^ 2 = (h.1 0 0 + h.1 1 1) • h.1 - 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
              not_false_eq_true, Matrix.one_apply_ne] <;>
            (first | linear_combination -hdet | ring)
        have h1 : h.1 ^ 2 = 1 := by
          simpa [Matrix.SpecialLinearGroup.coe_pow] using congrArg Subtype.val hh_sq
        have hsm : (h.1 0 0 + h.1 1 1) • h.1 = 0 := by
          rw [h1] at hch
          ext i j
          have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M i j) hch
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
          linear_combination -hij + ((1 : Matrix (Fin 2) (Fin 2) F) i j) * h2
        by_contra htr_ne
        have hh0 : h.1 = 0 := by
          ext i j
          have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M i j) hsm
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
          exact (mul_eq_zero.mp hij).resolve_left htr_ne
        have hdet0 := h.2
        rw [hh0, Matrix.det_zero] at hdet0
        exact zero_ne_one hdet0
      have hh_ne1 : (QuotientGroup.mk h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1 := by
        rwa [hh]
      obtain ⟨P, hP⟩ := exists_gl2_conj_uMat_one_of_trace_eq_two hh_ne1 (by rw [htr_h, h2])
      have hcomm : gl2ConjPSL2 P (QuotientGroup.mk g) ∈
          Subgroup.centralizer ({uElem (1 : F)} : Set _) := by
        refine Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ ?_
        rw [Set.mem_singleton_iff.mp hm]
        have hgy : y * QuotientGroup.mk g = QuotientGroup.mk g * y := by
          dsimp only [y]; rw [← pow_succ, ← pow_succ']
        have := congrArg (gl2ConjPSL2 P) hgy
        rw [map_mul, map_mul, ← hh, gl2ConjPSL2_mk, hP] at this
        exact this
      obtain ⟨a, ha⟩ := (mem_centralizer_uElem_one_iff _).mp hcomm
      rw [gl2ConjPSL2_mk] at ha
      have htr_eq := sl2_trace_eq_zero_of_mk_eq_uElem h2 ha
      rw [sl2_trace_conj] at htr_eq
      exact ht htr_eq
    have _ : Nontrivial W := hirr.1
    exact not_finite_inducedYDModule_of_odd_orderOf_real hx hodd hreal ρ

end EvenCharCollapse

/-! ### 3. Odd-Characteristic Unipotent Collapse -/

section OddUnipotentCollapse

private lemma two_mul_card_squares_units {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {S : Finset Fˣ} (hS : ∀ u : Fˣ, u ∈ S ↔ IsSquare u) :
    2 * S.card = Fintype.card F - 1 := by
  classical
  have hfib : ∀ u ∈ S, (Finset.univ.filter fun x : Fˣ ↦ x ^ 2 = u).card = 2 := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := (hS u).mp hu
    have hx₀_sq : x₀ ^ 2 = u := by rw [sq, ← hx₀]
    have hset : Finset.univ.filter (fun x : Fˣ ↦ x ^ 2 = u) = {x₀, -x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hmul : (x.1 - x₀.1) * (x.1 + x₀.1) = 0 := by
          have h1 : x.1 ^ 2 = x₀.1 ^ 2 := by
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hx.trans hx₀_sq.symm)
          linear_combination h1
        rcases mul_eq_zero.mp hmul with h1 | h2'
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
        · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2'))
      · rintro (rfl | rfl)
        · exact hx₀_sq
        · rw [neg_sq, hx₀_sq]
    have hne : x₀ ≠ -x₀ := fun h ↦ by
      have hval : x₀.1 = -x₀.1 := congrArg Units.val h
      have hmul : (2 : F) * x₀.1 = 0 := by linear_combination hval
      exact (mul_eq_zero.mp hmul).elim h2 x₀.ne_zero
    rw [hset, Finset.card_pair hne]
  have hsum : Fintype.card Fˣ =
      ∑ u ∈ S, (Finset.univ.filter fun x : Fˣ ↦ x ^ 2 = u).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fˣ ↦ x ^ 2) (s := Finset.univ) (t := S)
      (fun x _ ↦ (hS (x ^ 2)).mpr ⟨x, sq x⟩)
  rw [← Fintype.card_units F, hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    mul_comm]

private lemma sum_squares_units_eq_zero {F : Type*} [Field F]
    {S : Finset Fˣ} (hS : ∀ u : Fˣ, u ∈ S ↔ IsSquare u) (hcard : 2 ≤ S.card) :
    (∑ u ∈ S, u.1) = 0 := by
  classical
  have hlt : 1 < S.card := by omega
  obtain ⟨a, haS, ha1⟩ := Finset.exists_mem_ne hlt (1 : Fˣ)
  have hmul_S : S.image (fun u : Fˣ ↦ a * u) = S := by
    have hsub : S.image (fun u : Fˣ ↦ a * u) ⊆ S := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ra, hra⟩ := (hS a).mp haS
      obtain ⟨ru, hru⟩ := (hS u).mp hu
      exact (hS (a * u)).mpr ⟨ra * ru, by rw [hra, hru, mul_mul_mul_comm]⟩
    exact Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (Finset.card_image_of_injective S (mul_right_injective a)).symm)
  have hsum_eq : a.1 * (∑ u ∈ S, u.1) = ∑ u ∈ S, u.1 := by
    rw [Finset.mul_sum]
    conv_rhs => rw [← hmul_S]
    rw [Finset.sum_image (fun x _ y _ hxy ↦ mul_left_cancel hxy)]
    rfl
  have ha1' : a.1 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h)
  exact (mul_eq_zero.mp
    (by linear_combination hsum_eq : (a.1 - 1) * (∑ u ∈ S, u.1) = 0)).resolve_left ha1'

private lemma not_finite_psl2_char_three_unipotent {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Fintype F] [CharP F 3]
    (h4 : 4 ≤ Fintype.card F) [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({uElem (1 : F)} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (uElem (1 : F)) ρ)) := by
  classical
  intro hfin
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (by linear_combination h3 - h0)
  obtain ⟨χ, v₀, hv₀_wt, hv₀_ne, hact, hχ0, hχadd, hχne0, hχ1⟩ := exists_uElem_character hirr hfin
  let ζ : K := χ 1
  have hζ0 : ζ ≠ 0 := hχne0 1
  have hζ1 : ζ ≠ 1 := hχ1
  have hχcube : ∀ a : F, χ a ^ 3 = 1 := fun a ↦ by
    have ha3 : a + a + a = 0 := by linear_combination a * h3
    rw [pow_succ, sq, ← hχadd, ← hχadd, ha3, hχ0]
  have hζ3 : ζ ^ 3 = 1 := hχcube 1
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := fun hsq ↦ hζ1 (by linear_combination hζ3 - ζ * hsq)
  have hζ_poly : ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hζ3 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hζ1)
  have hχ_cases : ∀ a : F, χ a = 1 ∨ χ a = ζ ∨ χ a = ζ ^ 2 := fun a ↦ by
    have hfac : (χ a - 1) * (χ a - ζ) * (χ a - ζ ^ 2) = 0 := by
      linear_combination hχcube a - (χ a ^ 2 - χ a * ζ) * hζ_poly - hζ3
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1 | h2'
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
  let S : Finset Fˣ := Finset.univ.filter fun u : Fˣ ↦ IsSquare u
  have hS_iff : ∀ u : Fˣ, u ∈ S ↔ IsSquare u := fun u ↦ by simp [S]
  have h2S : 2 * S.card = Fintype.card F - 1 := two_mul_card_squares_units h2 hS_iff
  have hS_ge2 : 2 ≤ S.card := by omega
  have hS_sum : (∑ u ∈ S, u.1) = 0 := sum_squares_units_eq_zero hS_iff hS_ge2
  have h1S : (1 : Fˣ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, (mul_one 1).symm⟩⟩
  by_cases hex : ∃ a ∈ S.erase 1, χ (a.1 + (a⁻¹).1) = ζ
  · obtain ⟨a, ha, ha_χ⟩ := hex
    obtain ⟨ha1, haS⟩ := Finset.mem_erase.mp ha
    let s : Fin 2 → Fˣ := ![1, a]
    have hs_inj : Function.Injective s := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm ha1
      · exact absurd hij ha1
      · rfl
    have hsq : ∀ i : Fin 2, IsSquare (s i) := fun i ↦ by
      fin_cases i
      · exact ⟨1, (mul_one 1).symm⟩
      · exact (Finset.mem_filter.mp haS).2
    obtain ⟨v, hli, hbraid⟩ := exists_uElem_square_braided_family hv₀_wt hv₀_ne hact hs_inj hsq
    have hv_eq : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [← hv_eq] at hli
    exact not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one hli hζ2_ne1
      (by rw [← hχadd, add_comm, ha_χ, ← pow_succ, hζ3])
      (by simpa [s, ζ] using hbraid 0 0)
      (by simpa [s, ζ] using hbraid 1 1)
      (by simpa [s] using hbraid 0 1)
      (by simpa [s] using hbraid 1 0)
      hfin
  · push Not at hex
    let E₂ : Finset Fˣ := (S.erase 1).filter fun a : Fˣ ↦ χ (a.1 + (a⁻¹).1) = ζ ^ 2
    have hsum_erase : (∑ a ∈ S.erase 1, a.1) = -1 := by
      have h1 := Finset.add_sum_erase S (fun a : Fˣ ↦ a.1) h1S
      rw [hS_sum, Units.val_one] at h1
      linear_combination h1
    have hsum_inv : (∑ a ∈ S.erase 1, (a⁻¹).1) = -1 := by
      have himg : (S.erase 1).image (fun a : Fˣ ↦ a⁻¹) = S.erase 1 := by
        have hsub : (S.erase 1).image (fun a : Fˣ ↦ a⁻¹) ⊆ S.erase 1 := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨ha1, haS⟩ := Finset.mem_erase.mp ha
          obtain ⟨r, hr⟩ := (Finset.mem_filter.mp haS).2
          exact Finset.mem_erase.mpr ⟨inv_ne_one.mpr ha1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r⁻¹, by rw [hr, mul_inv]⟩⟩⟩
        exact Finset.eq_of_subset_of_card_le hsub
          (le_of_eq (Finset.card_image_of_injective _ inv_injective).symm)
      have heq : (∑ a ∈ S.erase 1, (a⁻¹).1) = ∑ a ∈ S.erase 1, a.1 := by
        conv_rhs => rw [← himg]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ inv_injective h)]
      rw [heq, hsum_erase]
    have hprod_tot : (∏ a ∈ S.erase 1, χ (a.1 + (a⁻¹).1)) = ζ := by
      rw [← char_map_sum hχ0 hχadd, Finset.sum_add_distrib, hsum_erase, hsum_inv]
      have hneg2 : (-1 : F) + (-1 : F) = 1 := by linear_combination -h3
      rw [hneg2]
    have hprod_E₂ : (∏ a ∈ S.erase 1, χ (a.1 + (a⁻¹).1)) = (ζ ^ 2) ^ E₂.card := by
      have hsplit : (∏ a ∈ S.erase 1, χ (a.1 + (a⁻¹).1)) =
          (∏ a ∈ E₂, χ (a.1 + (a⁻¹).1)) *
            ∏ a ∈ (S.erase 1).filter (fun a : Fˣ ↦ χ (a.1 + (a⁻¹).1) ≠ ζ ^ 2),
              χ (a.1 + (a⁻¹).1) := by
        simpa [E₂] using (Finset.prod_filter_mul_prod_filter_not (S.erase 1)
          (fun a : Fˣ ↦ χ (a.1 + (a⁻¹).1) = ζ ^ 2) (fun a : Fˣ ↦ χ (a.1 + (a⁻¹).1))).symm
      rw [hsplit]
      have h1 : (∏ a ∈ E₂, χ (a.1 + (a⁻¹).1)) = (ζ ^ 2) ^ E₂.card := by
        rw [Finset.prod_congr rfl (fun a ha ↦ (Finset.mem_filter.mp ha).2), Finset.prod_const]
      have h2' : (∏ a ∈ (S.erase 1).filter (fun a : Fˣ ↦ χ (a.1 + (a⁻¹).1) ≠ ζ ^ 2),
          χ (a.1 + (a⁻¹).1)) = 1 := by
        refine Finset.prod_eq_one fun a ha ↦ ?_
        obtain ⟨haS, hne2⟩ := Finset.mem_filter.mp ha
        rcases hχ_cases (a.1 + (a⁻¹).1) with h | h | h
        · exact h
        · exact absurd h (hex a haS)
        · exact absurd h hne2
      rw [h1, h2', mul_one]
    have hpow_eq : (ζ ^ 2) ^ E₂.card = ζ := hprod_E₂.symm.trans hprod_tot
    have hE₂_ge2 : 2 ≤ E₂.card := by
      by_contra hlt
      have hcases : E₂.card = 0 ∨ E₂.card = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0, pow_zero] at hpow_eq; exact hζ1 hpow_eq.symm
      · rw [h1, pow_one] at hpow_eq
        exact hζ1 ((mul_eq_zero.mp (by linear_combination hpow_eq : ζ * (ζ - 1) = 0)).elim
          (fun h ↦ absurd h hζ0) sub_eq_zero.mp)
    let V := {u : Fˣ // IsSquare u}
    have _ : Nonempty V := ⟨⟨1, ⟨1, (mul_one 1).symm⟩⟩⟩
    let adj : V → V → Prop := fun u v ↦ u.1 * v.1⁻¹ ∈ E₂
    have hirr_g : ∀ u : V, ¬ adj u u := fun u h ↦ by
      simp only [adj, mul_inv_cancel, E₂, Finset.mem_filter, Finset.mem_erase] at h
      exact h.1.1 rfl
    have hsym_g : ∀ u v : V, adj u v → adj v u := fun u v h ↦ by
      obtain ⟨huvS, huv_χ⟩ := Finset.mem_filter.mp h
      obtain ⟨huv1, huvSq⟩ := Finset.mem_erase.mp huvS
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp huvSq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨r⁻¹, ?_⟩⟩⟩, ?_⟩
      · intro h1; exact huv1 (by rw [← inv_inv (u.1 * v.1⁻¹), mul_inv_rev, inv_inv, h1, inv_one])
      · have hinv : v.1 * u.1⁻¹ = (u.1 * v.1⁻¹)⁻¹ := by group
        rw [hinv, hr, mul_inv]
      · have hval : (v.1 * u.1⁻¹).1 + ((v.1 * u.1⁻¹)⁻¹).1 =
            (u.1 * v.1⁻¹).1 + ((u.1 * v.1⁻¹)⁻¹).1 := by
          simp [mul_inv_rev, add_comm]
        rw [hval]; exact huv_χ
    have hdeg_g : ∀ u : V, 2 ≤ (Finset.univ.filter (adj u)).card := fun u ↦ by
      let mapE : Fˣ → V := fun c ↦
        if hc : c ∈ E₂ then
          ⟨c⁻¹ * u.1, by
            obtain ⟨r, hr⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp
              (Finset.mem_filter.mp hc).1).2).2
            obtain ⟨ru, hru⟩ := u.2
            exact ⟨r⁻¹ * ru, by rw [hr, hru, mul_inv, mul_mul_mul_comm]⟩⟩
        else u
      have hbij : E₂.image mapE = Finset.univ.filter (adj u) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, adj]
        constructor
        · rintro ⟨c, hc, rfl⟩
          simp only [mapE, hc, ↓reduceDIte]
          have : u.1 * (c⁻¹ * u.1)⁻¹ = c := by group
          rwa [this]
        · intro hv
          refine ⟨u.1 * v.1⁻¹, hv, ?_⟩
          apply Subtype.ext
          simp only [mapE, hv, ↓reduceDIte]
          group
      have hinj : Set.InjOn mapE (E₂ : Set Fˣ) := fun a ha b hb hab ↦ by
        have hval := congrArg Subtype.val hab
        simp only [mapE, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, ↓reduceDIte] at hval
        exact inv_injective (mul_right_cancel hval)
      rw [← hbij, Finset.card_image_of_injOn hinj]
      exact hE₂_ge2
    obtain ⟨k, hk3, f, hf_cycle⟩ := exists_chordless_cycle_of_two_le_deg adj hirr_g hsym_g hdeg_g
    let s : Fin k → Fˣ := fun i ↦ (f i).1
    have hs_inj : Function.Injective s := fun i j hij ↦ f.injective (Subtype.ext hij)
    obtain ⟨v, hli, hbraid⟩ := exists_uElem_square_braided_family hv₀_wt hv₀_ne hact hs_inj
      (fun i ↦ (f i).2)
    let q : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ χ ((s i).1 * (s j)⁻¹.1)
    have hζinv : ζ ^ 2 = ζ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hζ3]
    exact not_finite_braidedNicholsAlgebra_of_cycle_braiding hk3 hli q hζ0 hζ1
      (fun i j ↦ hχne0 _) (fun i j ↦ hbraid i j)
      (fun i ↦ by simp [q, ζ])
      (fun i j hij ↦ by
        simp only [q, Matrix.of_apply, ← hχadd]
        have hval : (s i).1 * (s j)⁻¹.1 + (s j).1 * (s i)⁻¹.1 =
            (s i * (s j)⁻¹).1 + ((s i * (s j)⁻¹)⁻¹).1 := by
          simp [mul_inv_rev]
        rw [hval]
        have hmem_erase : s i * (s j)⁻¹ ∈ S.erase 1 := by
          refine Finset.mem_erase.mpr ⟨fun h1 ↦ ne_of_lt hij (hs_inj (mul_inv_eq_one.mp h1)), ?_⟩
          obtain ⟨ri, hri⟩ := (f i).2
          obtain ⟨rj, hrj⟩ := (f j).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨ri * rj⁻¹, by
              change (f i).1 * (f j).1⁻¹ = _
              rw [hri, hrj, mul_inv, mul_mul_mul_comm]⟩⟩
        split_ifs with hedge
        · have hadj : adj (f i) (f j) := (hf_cycle i j hij).mpr hedge
          rw [(Finset.mem_filter.mp hadj).2, hζinv]
        · have hnadj : ¬ adj (f i) (f j) := fun h ↦ hedge ((hf_cycle i j hij).mp h)
          rcases hχ_cases ((s i * (s j)⁻¹).1 + ((s i * (s j)⁻¹)⁻¹).1) with h1 | hζe | hζ2
          · exact h1
          · exact absurd hζe (hex _ hmem_erase)
          · exact absurd (Finset.mem_filter.mpr ⟨hmem_erase, hζ2⟩) hnadj)
      hfin

private lemma not_finite_psl2_char_ge_seven_unipotent {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp7 : 7 ≤ p) (hnsq : ¬ IsSquare (-1 : F))
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({uElem (1 : F)} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (uElem (1 : F)) ρ)) := by
  classical
  intro hfin
  obtain ⟨χ, v₀, hv₀_wt, hv₀_ne, hact, hχ0, hχadd, hχne0, hχ1⟩ := exists_uElem_character hirr hfin
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  let Sp : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare u
  have hSp_iff : ∀ u : (ZMod p)ˣ, u ∈ Sp ↔ IsSquare u := fun u ↦ by simp [Sp]
  have h2Sp : 2 * Sp.card = Fintype.card (ZMod p) - 1 := two_mul_card_squares_units h2p hSp_iff
  have hcard_p : Fintype.card (ZMod p) = p := ZMod.card p
  have hSp_ge2 : 2 ≤ Sp.card := by omega
  have hSp_sum : (∑ u ∈ Sp, u.1) = 0 := sum_squares_units_eq_zero hSp_iff hSp_ge2
  have h1Sp : (1 : (ZMod p)ˣ) ∈ Sp :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, (mul_one 1).symm⟩⟩
  let k : ℕ := Sp.card
  have hk2 : 2 ≤ k := hSp_ge2
  let e₀ : Fin k ≃ Sp := (Fintype.equivFinOfCardEq (Fintype.card_coe Sp)).symm
  let j₀ : Fin k := e₀.symm ⟨1, h1Sp⟩
  let e : Fin k ≃ Sp := (Equiv.swap ⟨0, by omega⟩ j₀).trans e₀
  have he0 : (e ⟨0, by omega⟩).1 = 1 := by
    change (e₀ (Equiv.swap ⟨0, by omega⟩ j₀ ⟨0, by omega⟩)).1 = 1
    simp [j₀]
  let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  let s : Fin k → Fˣ := fun i ↦ Units.map φ.toMonoidHom (e i).1
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    have hval : φ (e i).1.1 = φ (e j).1.1 := congrArg Units.val hij
    exact e.injective (Subtype.ext (Units.ext (φ.injective hval)))
  have hsq : ∀ i : Fin k, IsSquare (s i) := fun i ↦ by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp (e i).2).2
    exact ⟨Units.map φ.toMonoidHom r, by dsimp only [s]; rw [hr, map_mul]⟩
  have hs0 : s ⟨0, by omega⟩ = 1 := by
    dsimp only [s]; rw [he0, map_one]
  obtain ⟨v, hli, hbraid⟩ := exists_uElem_square_braided_family hv₀_wt hv₀_ne hact hs_inj hsq
  let q : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ χ ((s i).1 * (s j)⁻¹.1)
  have hsum_s : (∑ i : Fin k, (s i).1) = 0 := by
    have h1 : (∑ i : Fin k, (s i).1) = φ (∑ i : Fin k, (e i).1.1) := by
      rw [map_sum]; rfl
    have h2' : (∑ i : Fin k, (e i).1.1) = ∑ u ∈ Sp, u.1 := by
      rw [Equiv.sum_comp e (fun u : Sp ↦ u.1.1), Finset.sum_coe_sort]
    rw [h1, h2', hSp_sum, map_zero]
  have htot : (∏ a : Fin k, ∏ b : Fin k, q a b) = 1 := by
    simp only [q, Matrix.of_apply, ← char_map_sum hχ0 hχadd]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hsum_s, zero_mul, Finset.sum_const_zero, hχ0]
  have hχ1_pow_p : (χ 1) ^ p = 1 := by
    rw [← char_map_natCast hχ0 hχadd, CharP.cast_eq_zero F p, hχ0]
  have hord_χ1 : orderOf (χ 1) = p := orderOf_eq_prime hχ1_pow_p hχ1
  have hstar : ∀ r : Fin k, r.1 ≠ 0 → q ⟨0, by omega⟩ r * q r ⟨0, by omega⟩ ≠ 1 := by
    intro r _
    simp only [q, Matrix.of_apply, hs0, Units.val_one, one_mul, inv_one, mul_one, ← hχadd]
    let z : ZMod p := ((e r).1⁻¹).1 + (e r).1.1
    have hφz : (s r)⁻¹.1 + (s r).1 = φ z := (map_add φ _ _).symm
    rw [hφz]
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      have hsq_p : (e r).1.1 ^ 2 = -1 := by
        have hmul := congrArg (· * (e r).1.1) hz0
        simp only [z, add_mul, Units.inv_mul, zero_mul] at hmul
        rw [sq]; linear_combination hmul
      apply hnsq
      refine ⟨φ (e r).1.1, ?_⟩
      rw [← map_mul, ← sq, hsq_p, map_neg, map_one]
    have hval_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 ↦ hz_ne0 ((ZMod.val_eq_zero z).mp h0))
    have hval_lt : z.val < p := ZMod.val_lt z
    have hφz_cast : φ z = (z.val : F) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast φ z.val
    rw [hφz_cast, char_map_natCast hχ0 hχadd]
    intro hpow1
    have hdvd : p ∣ z.val := by
      conv_lhs => rw [← hord_χ1]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hle := Nat.le_of_dvd hval_pos hdvd
    omega
  exact not_finite_braidedNicholsAlgebra_of_star_prod_eq_one hk2 hli q
    (fun i j ↦ hχne0 _) (fun i j ↦ hbraid i j) htot hstar hfin

private lemma not_finite_psl2_odd_unipotent {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (h4 : 4 ≤ Fintype.card F)
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1)
    (ht4 : (g.1 0 0 + g.1 1 1) ^ 2 = 4)
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({(QuotientGroup.mk g :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
        (QuotientGroup.mk g) ρ)) := by
  have hp_prime : p.Prime := Fact.out
  have htr_pm : g.1 0 0 + g.1 1 1 = 2 ∨ g.1 0 0 + g.1 1 1 = -2 := by
    have hfac : (g.1 0 0 + g.1 1 1 - 2) * (g.1 0 0 + g.1 1 1 + 2) = 0 := by
      linear_combination ht4
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
  have hex_P : ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ,
      gl2ConjPSL2 P (QuotientGroup.mk g) = uElem (1 : F) := by
    rcases htr_pm with ht2 | htneg2
    · obtain ⟨P, hP⟩ := exists_gl2_conj_uMat_one_of_trace_eq_two hg ht2
      exact ⟨P, by rw [gl2ConjPSL2_mk, hP]; rfl⟩
    · have hmk_neg : (QuotientGroup.mk (-g) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
          QuotientGroup.mk g := by
        rw [show -g = (-1) * g by simp, QuotientGroup.mk_mul,
          show (QuotientGroup.mk (-1 : Matrix.SpecialLinearGroup (Fin 2) F) :
            Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = 1 from by
            rw [QuotientGroup.eq_one_iff,
              Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]; exact Or.inr rfl,
          one_mul]
      have htr_neg : (-g).1 0 0 + (-g).1 1 1 = 2 := by
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linear_combination -htneg2
      obtain ⟨P, hP⟩ := exists_gl2_conj_uMat_one_of_trace_eq_two (hmk_neg.symm ▸ hg) htr_neg
      exact ⟨P, by rw [← hmk_neg, gl2ConjPSL2_mk, hP]; rfl⟩
  obtain ⟨P, hP⟩ := hex_P
  refine not_finite_inducedYD_of_mulEquiv_eq (gl2ConjPSL2 P) hP hirr fun ρ' hirr' hfin' ↦ ?_
  by_cases hsq : IsSquare (-1 : F)
  · have hu1 : uElem (1 : F) ≠ 1 := fun h1 ↦
      one_ne_zero (α := F) (uElem_injective (h1.trans uElem_zero.symm))
    have hord_u : orderOf (uElem (1 : F)) = p :=
      orderOf_eq_prime (by rw [uElem_pow, mul_one, CharP.cast_eq_zero F p, uElem_zero]) hu1
    have hodd : Odd (orderOf (uElem (1 : F))) := hord_u ▸ hp_prime.odd_of_ne_two hp2
    have hreal := isReal_psl2_of_isSquare_neg_one hsq hu1
    have _ : Nontrivial W := hirr'.1
    exact not_finite_inducedYDModule_of_odd_orderOf_real hu1 hodd hreal ρ' hfin'
  · by_cases hp3 : p = 3
    · subst hp3
      exact not_finite_psl2_char_three_unipotent h4 hirr' hfin'
    · have hp5 : p ≠ 5 := by
        intro h5
        subst h5
        apply hsq
        refine ⟨2, ?_⟩
        have h50 : (5 : F) = 0 := CharP.cast_eq_zero F 5
        linear_combination -h50
      have hp7 : 7 ≤ p := by
        have hge2 : 2 ≤ p := hp_prime.two_le
        have hne4 : p ≠ 4 := fun h4' ↦ by rw [h4'] at hp_prime; exact absurd hp_prime (by decide)
        have hne6 : p ≠ 6 := fun h6' ↦ by rw [h6'] at hp_prime; exact absurd hp_prime (by decide)
        omega
      exact not_finite_psl2_char_ge_seven_unipotent hp7 hsq hirr' hfin'

end OddUnipotentCollapse

/-! ### 4. Main Classification Theorem over $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ -/

section MainTheorem

/-- Pure-proof under standard Lean axioms of the Freyre–Graña–Vendramin classification theorem for
finite-dimensional
simple Yetter–Drinfeld Nichols algebras over $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ ($p^m \ge 4$). -/
theorem psl2_simple_yd_nichols_classification_proof
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)} (hx : x ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({x} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) x ρ))) :
    Odd (p ^ m) ∧ Even (orderOf x) ∧ 4 ≤ orderOf x ∧
      ∀ w : W, ρ ⟨x, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by subst h; rfl⟩ w = -w := by
  have hp_prime : p.Prime := Fact.out
  have hm1 : 1 ≤ m := hp.2.1
  have h4le : 4 ≤ p ^ m := hp.four_le
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m (by omega)]
  have h4F : 4 ≤ Fintype.card (GaloisField p m) := by omega
  let _ : CharP (GaloisField p m) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p m) p).mp inferInstance
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : GaloisField 2 m) = 0 := CharP.cast_eq_zero (GaloisField 2 m) 2
    exact (not_finite_psl2_char_two h2 h4F hx hirr hfin).elim
  · have hodd_q : Odd (p ^ m) := (hp_prime.odd_of_ne_two hp2).pow
    have h2 : (2 : GaloisField p m) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p m) p 2).mp (by simpa using h0)
      exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp_prime.two_le)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    by_cases ht0 : g.1 0 0 + g.1 1 1 = 0
    · exact (not_finite_psl2_of_trace_zero_odd h2 hx ht0 hirr hfin).elim
    · by_cases ht4 : (g.1 0 0 + g.1 1 1) ^ 2 = 4
      · exact (not_finite_psl2_odd_unipotent hp2 h4F hx ht4 hirr hfin).elim
      · have hreal := isReal_psl2_of_trace_sq_ne_four h2 hx ht4
        have hxinv : (QuotientGroup.mk g :
            Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) ≠
            (QuotientGroup.mk g)⁻¹ := by
          intro heq
          have hsq : (QuotientGroup.mk (g ^ 2) :
              Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) = 1 := by
            rw [QuotientGroup.mk_pow, sq]
            exact mul_eq_one_iff_eq_inv.mpr heq
          rw [QuotientGroup.eq_one_iff,
            Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hsq
          have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 :=
            Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
          have hch : g.1 ^ 2 = (g.1 0 0 + g.1 1 1) • g.1 - 1 := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
                Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
                Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
                not_false_eq_true, Matrix.one_apply_ne] <;>
              (first | linear_combination -hdet | ring)
          rcases hsq with hpos | hneg
          · have hg2 : g.1 ^ 2 = 1 := by
              simpa [Matrix.SpecialLinearGroup.coe_pow] using congrArg Subtype.val hpos
            rw [hg2] at hch
            have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField p m) ↦ M 0 1) hch
            have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField p m) ↦ M 1 0) hch
            have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField p m) ↦ M 0 0) hch
            have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField p m) ↦ M 1 1) hch
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at h01 h10 h00 h11
            have hb0 : g.1 0 1 = 0 := (mul_eq_zero.mp h01.symm).resolve_left ht0
            have hc0 : g.1 1 0 = 0 := (mul_eq_zero.mp h10.symm).resolve_left ht0
            have had : g.1 0 0 = g.1 1 1 :=
              sub_eq_zero.mp ((mul_eq_zero.mp (by
                linear_combination h11 - h00 :
                  (g.1 0 0 + g.1 1 1) * (g.1 0 0 - g.1 1 1) = 0)).resolve_left ht0)
            have ha2 : g.1 0 0 ^ 2 = 1 := by
              rw [sq]; linear_combination hdet + g.1 0 0 * had + g.1 0 1 * hc0
            rcases sq_eq_one_iff.mp ha2 with ha1 | han1
            · apply hx
              have hg1 : g = 1 := by
                apply Subtype.ext; ext i j
                fin_cases i <;> fin_cases j <;> simp [ha1, ← had, hb0, hc0]
              rw [hg1, QuotientGroup.mk_one]
            · apply hx
              have hgn : g = -1 := by
                apply Subtype.ext; ext i j
                fin_cases i <;> fin_cases j <;> simp [han1, ← had, hb0, hc0]
              rw [hgn, QuotientGroup.eq_one_iff,
                Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
              exact Or.inr rfl
          · have hg2 : g.1 ^ 2 = -1 := by
              simpa [Matrix.SpecialLinearGroup.coe_pow] using congrArg Subtype.val hneg
            rw [hg2] at hch
            have hsm : (g.1 0 0 + g.1 1 1) • g.1 = 0 := by
              ext i j
              have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField p m) ↦ M i j) hch
              simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                Matrix.zero_apply] at hij ⊢
              linear_combination -hij
            have hg0 : g.1 = 0 := by
              ext i j
              have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (GaloisField p m) ↦ M i j) hsm
              simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
              exact (mul_eq_zero.mp hij).resolve_left ht0
            have hdet0 := g.2
            rw [hg0, Matrix.det_zero] at hdet0
            exact zero_ne_one hdet0
        exact ⟨hodd_q, even_orderOf_ge_four_neg_id_of_real_ne_inv hx hxinv hreal hirr hfin⟩

end MainTheorem

end NicholsAlgebra
