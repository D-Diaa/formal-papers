module

public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerIteration
public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorPlanarAlgebra
public import PaperLib.Analysis.VonNeumannAlgebra.CoxeterPathAlgebra

import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.TemperleyLiebTower
import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.ConnesAmenableBridge

/-!
# Higher Relative Commutant Temperley–Lieb Bridge and Discrete-Series Jones Towers

This module establishes the Temperley–Lieb planar algebra bridge on the higher relative commutants
of any concrete Jones subfactor tower and constructs explicit approximately finite-dimensional
(AFD) Type $\mathrm{II}_1$ subfactor towers on $\ell^2(\mathbb{N})$ realizing every discrete Jones
index value $\beta_m = 4\cos^2(\pi/m)$ ($m \ge 3$) with non-vanishing Jones projections and genuine
subfactor index $[A_1 : A_0] = 4\cos^2(\pi/m)$.

## Main declarations

* `PaperLib.VonNeumannAlgebra.higherRelCommutant_mono`,
  `PaperLib.VonNeumannAlgebra.isTLJProjectionFamily_higherRelCommutant`,
  `PaperLib.VonNeumannAlgebra.jonesTowerTLHom`, `PaperLib.VonNeumannAlgebra.jonesTowerTLHom_e`,
  `PaperLib.VonNeumannAlgebra.jonesTowerTLHom_strandIncl`: canonical Temperley–Lieb $*$-algebra
  homomorphisms into $P_k = A_0' \cap A_k$ of any `JonesSubfactorTower`, compatible with
  strand inclusions.
* `PaperLib.VonNeumannAlgebra.exists_afd_jonesSubfactorTower_one`: trivial index-$1$ ($m = 3$)
  AFD Type $\mathrm{II}_1$ subfactor tower on $\ell^2(\mathbb{N})$ with non-vanishing projections
  and subfactor index $1$.
* `PaperLib.VonNeumannAlgebra.exists_afd_jonesSubfactorTower_discrete`: AFD Type $\mathrm{II}_1$
  Jones subfactor tower on $\ell^2(\mathbb{N})$ realizing every discrete index
  $4\cos^2(\pi/m)$ ($m \ge 3$) with non-vanishing projections and genuine subfactor index.

All proofs use only standard Lean axioms.
-/

public section

open scoped ENNReal InnerProductSpace InnerProduct ContinuousLinearMap ComplexOrder
  TauCeti.TemperleyLieb Pointwise
open TauCeti VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

/-! ### Section 1: Higher Relative Commutant Temperley–Lieb Bridge -/

section HigherRelCommutantBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℝ}

/-- The higher relative commutants `higherRelCommutant T k = A_0' ∩ A_k` form an increasing
sequence of concrete von Neumann algebras. -/
theorem higherRelCommutant_mono (T : JonesSubfactorTower H N) :
    Monotone (higherRelCommutant T) := fun _ _ hjk _ hx ↦ by
  rw [higherRelCommutant_def, relCommutant_def, mem_inf] at hx ⊢; exact ⟨T.alg_mono hjk hx.1, hx.2⟩

/-- For any concrete Jones subfactor tower `T` of index `N` and every `k : ℕ`, the Jones
projections `T.proj i` (`0 ≤ i < k - 1`) form a Temperley–Lieb–Jones projection family of index
parameter `N` inside `higherRelCommutant T k`. -/
theorem isTLJProjectionFamily_higherRelCommutant (T : JonesSubfactorTower H N) (k : ℕ) :
    TauCeti.TemperleyLieb.IsTLJProjectionFamily N
      (fun i : Fin (k - 1) ↦
        (⟨T.proj i.1, jonesProj_mem_higherRelCommutant T (by omega)⟩ :
          higherRelCommutant T k)) := by
  rw [TauCeti.TemperleyLieb.isTLJProjectionFamily_iff]
  refine ⟨lt_of_lt_of_le zero_lt_one T.one_le_index,
    fun i ↦ ⟨Subtype.ext (T.isStarProjection_proj i.1).isIdempotentElem.eq,
      Subtype.ext (T.isStarProjection_proj i.1).isSelfAdjoint.star_eq⟩,
    fun i j hij ↦ hij.elim (fun h ↦ Subtype.ext (T.proj_comm_of_add_two_le h))
      (fun h ↦ Subtype.ext (T.proj_comm_of_add_two_le h).symm),
    fun i j hij ↦ Subtype.ext <| by
      change T.proj i.1 * T.proj j.1 * T.proj i.1 = (N : ℂ)⁻¹ • T.proj i.1
      rcases hij with h | h
      · rw [← h, T.proj_mul_succ_mul i.1, ← Complex.coe_smul, Complex.ofReal_inv]
      · rw [← h, T.succ_mul_proj_mul j.1, ← Complex.coe_smul, Complex.ofReal_inv]⟩

/-- Canonical unital $*$-algebra homomorphism
$\mathrm{TL}_k(\sqrt{N}) \to A_0' \cap A_k$ sending each Temperley–Lieb generator $e_i$ to
$\sqrt{N}\, e_{i+1}$. -/
noncomputable def jonesTowerTLHom (T : JonesSubfactorTower H N) (k : ℕ) :
    TauCeti.TemperleyLieb ℂ (Real.sqrt N : ℂ) k →⋆ₐ[ℂ] higherRelCommutant T k :=
  (isTLJProjectionFamily_higherRelCommutant T k).liftStarAlgHom

/-- Action of `jonesTowerTLHom` on Temperley–Lieb generators. -/
@[simp] theorem jonesTowerTLHom_e (T : JonesSubfactorTower H N) (k : ℕ) (i : Fin (k - 1)) :
    jonesTowerTLHom T k (TauCeti.TemperleyLieb.e (Real.sqrt N : ℂ) i) =
      (Real.sqrt N : ℂ) •
        (⟨T.proj i.1, jonesProj_mem_higherRelCommutant T (by omega)⟩ :
          higherRelCommutant T k) :=
  (isTLJProjectionFamily_higherRelCommutant T k).liftStarAlgHom_e i

/-- Tower compatibility of `jonesTowerTLHom` with `TauCeti.TemperleyLieb.strandIncl`. -/
theorem jonesTowerTLHom_strandIncl (T : JonesSubfactorTower H N) (k : ℕ)
    (x : TauCeti.TemperleyLieb ℂ (Real.sqrt N : ℂ) (k + 1)) :
    jonesTowerTLHom T (k + 2) (TauCeti.TemperleyLieb.strandIncl x) =
      inclusion (higherRelCommutant_mono T (Nat.le_succ (k + 1)))
        (jonesTowerTLHom T (k + 1) x) :=
  DFunLike.congr_fun (TauCeti.TemperleyLieb.hom_ext
    (F := (jonesTowerTLHom T (k + 2)).toAlgHom.comp TauCeti.TemperleyLieb.strandIncl)
    (G := (inclusion (higherRelCommutant_mono T (Nat.le_succ (k + 1)))).toAlgHom.comp
      (jonesTowerTLHom T (k + 1)).toAlgHom) fun i ↦ by
      change jonesTowerTLHom T (k + 2) (TauCeti.TemperleyLieb.strandIncl
        (TauCeti.TemperleyLieb.e (Real.sqrt N : ℂ) i)) =
        inclusion (higherRelCommutant_mono T (Nat.le_succ (k + 1)))
          (jonesTowerTLHom T (k + 1) (TauCeti.TemperleyLieb.e (Real.sqrt N : ℂ) i))
      rw [TauCeti.TemperleyLieb.strandIncl_e, jonesTowerTLHom_e, jonesTowerTLHom_e]
      exact Subtype.ext rfl) x

end HigherRelCommutantBridge

/-! ### Section 2: Trivial Index $N = 1$ ($m = 3$) Realization on $\ell^2(\mathbb{N})$ -/

section TrivialTower

/-- **Index-$1$ AFD Type $\mathrm{II}_1$ subfactor tower on $\ell^2(\mathbb{N})$**: taking every
stage equal to the concrete hyperfinite Type $\mathrm{II}_1$ factor $R$ on $\ell^2(\mathbb{N})$
and every Jones projection equal to $1$ yields a `JonesSubfactorTower` of index $1$ with
non-vanishing projections and genuine subfactor index $[A_1 : A_0] = 1$. -/
theorem exists_afd_jonesSubfactorTower_one :
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) 1)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal 1 := by
  obtain ⟨R, D, -, hAFD, hII1⟩ := exists_afd_isTypeII1Factor_lp_nat
  have h1ne : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : _ →L[ℂ] _ ↦ (f (lp.single 2 (0 : ℕ) (1 : ℂ))) 0) h
    simp at h0
  refine ⟨{ one_le_index := le_rfl, alg := fun _ ↦ R, alg_mono := fun _ _ _ ↦ le_rfl
            proj := fun _ ↦ 1
            isStarProjection_proj := fun _ ↦ ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩
            proj_mem_alg := fun _ ↦ one_mem R, proj_mem_commutant := fun _ ↦ one_mem R.commutant
            proj_comm_of_add_two_le := fun _ ↦ rfl
            proj_mul_succ_mul := fun _ ↦ by
              rw [inv_one, mul_one, mul_one]; exact (one_smul ℝ _).symm
            succ_mul_proj_mul := fun _ ↦ by
              rw [inv_one, mul_one, mul_one]; exact (one_smul ℝ _).symm },
    D, D, hAFD, hII1, hII1, fun _ ↦ h1ne,
    (subfactorIndex_self R hII1).trans ENNReal.ofReal_one.symm⟩

end TrivialTower

/-! ### Section 3: Discrete-Series Realization on $\ell^2(\mathbb{N})$ ($m \ge 3$) -/

section DiscreteRealization

/-- For every integer `m ≥ 3`, the discrete-series Jones index `4 cos²(π/m)` is realized by a
Jones subfactor tower on `ℓ²(ℕ)` whose level-`0` and level-`1` algebras are hyperfinite
Type `II₁` factors with non-vanishing Jones projections and genuine subfactor index
$[A_1 : A_0] = 4\cos^2(\pi/m)$. -/
theorem exists_afd_jonesSubfactorTower_discrete {m : ℕ} (hm : 3 ≤ m) :
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) (4 * Real.cos (Real.pi / m) ^ 2))
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞), (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal (4 * Real.cos (Real.pi / m) ^ 2) := by
  by_cases hm3 : m = 3
  · subst hm3
    rw [show 4 * Real.cos (Real.pi / (3 : ℕ)) ^ 2 = 1 by
      rw [Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num]
    exact exists_afd_jonesSubfactorTower_one
  · have hm4 : 4 ≤ m := by omega
    obtain ⟨H, _, _, _, _, hinfH, T0, D₀, D₁, h1_afd, hD₀, hD₁, hproj, hidx⟩ :=
      exists_biInfiniteTL_jonesSubfactorTower hm4
    obtain ⟨U⟩ := exists_linearIsometryEquiv_lp_nat hinfH
    let T := JonesSubfactorTower.mapLinearIsometryEquiv U T0
    have hT0 := JonesSubfactorTower.mapLinearIsometryEquiv_alg U T0 0
    have hT1 := JonesSubfactorTower.mapLinearIsometryEquiv_alg U T0 1
    obtain ⟨E₀, hE₀⟩ : ∃ D : T.alg 0 → ℝ≥0∞, StarProjection.IsTypeII1Factor (T.alg 0) D :=
      hT0.symm ▸ (exists_isTypeII1Factor_mapLinearIsometryEquiv_iff U _).mpr ⟨D₀, hD₀⟩
    obtain ⟨E₁, hE₁⟩ : ∃ D : T.alg 1 → ℝ≥0∞, StarProjection.IsTypeII1Factor (T.alg 1) D :=
      hT1.symm ▸ (exists_isTypeII1Factor_mapLinearIsometryEquiv_iff U _).mpr ⟨D₁, hD₁⟩
    exact ⟨T, E₀, E₁, hT1 ▸ h1_afd.mapLinearIsometryEquiv U, hE₀, hE₁, fun i h0 ↦ by
      rw [JonesSubfactorTower.mapLinearIsometryEquiv_proj] at h0
      exact hproj i (U.conjStarAlgEquiv.injective (h0.trans (map_zero _).symm)),
      by rw [hT0, hT1, subfactorIndex_mapLinearIsometryEquiv, hidx]⟩

end DiscreteRealization
end PaperLib.VonNeumannAlgebra
