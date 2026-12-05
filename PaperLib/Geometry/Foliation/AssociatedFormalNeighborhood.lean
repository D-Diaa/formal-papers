module

public import PaperLib.Geometry.Foliation.FormalNeighborhood
public import PaperLib.Geometry.Foliation.FormalCoordDiffeology
public import PaperLib.Geometry.Diffeology.PrincipalBundle
public import TauCeti.Geometry.Diffeology.Manifold

/-!
# Associated Formal Neighborhoods Along a Smooth Manifold

This module constructs the **associated formal neighborhood**
`(P × ℝ[[y₁, ..., y_d]]) / H` of codimension `d` along a finite-dimensional smooth manifold `L`
from a diffeological principal `H`-bundle `P → L` and a smooth homomorphism
`ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ`, proved solely under standard Lean axioms.

## Main declarations

- `FormalFoliation.AssociatedFormalSection`: smooth `H`-equivariant sections
  `P|_U → ℝ[[y₁, ..., y_d]]`, with `CommRing`, `Algebra ℝ`, and `@[simp]` evaluation lemmas.
- `FormalFoliation.associatedFormalNeighborhood`: the `FormalNeighborhood 𝓘(ℝ, E) L d` formed by
  associated formal sections, with restriction, filtration, augmentation, and local trivializations.
- `FormalFoliation.associatedSectionEquiv`: `ℝ`-algebra equivalence identifying
  `(associatedFormalNeighborhood P ρ hρ).Section U` with `AssociatedFormalSection P ρ U`, together
  with unfolding lemmas (`associatedFormalNeighborhood_carrier`, `associatedSectionEquiv_res_toFun`,
  `associatedSectionEquiv_aug_apply`, `associatedFormalNeighborhood_mem_fil_iff`).
-/

public section

noncomputable section

universe uE uL uH uT

open Bundle Manifold TopologicalSpace Diffeology TauCeti.Diffeology
open scoped ContDiff Manifold Topology

namespace FormalFoliation

section AssociatedFormalNeighborhood

private lemma dSmooth_coordAuto_algEquivHom {d : ℕ} :
    @Diffeology.DSmooth (MvPowerSeries.CoordAuto (Fin d) ℝ × MvPowerSeries (Fin d) ℝ)
      (MvPowerSeries (Fin d) ℝ)
      (@instDiffeologicalSpaceProd _ _ _ (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)))
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d))
      (fun p ↦ MvPowerSeries.CoordAuto.algEquivHom p.1 p.2) := by
  classical
  let _ : DiffeologicalSpace (MvPowerSeries (Fin d) ℝ) :=
    MvPowerSeries.mvPowerSeriesDiffeology (Fin d)
  rw [MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff]; intro α
  rw [Diffeology.dSmooth_iff]; intro n γ hγ; rw [Diffeology.isPlot_iff_contDiff]
  have hφ := MvPowerSeries.CoordAuto.isPlot_iff.mp
    (Diffeology.dSmooth_inv n _ (isPlot_prod_iff.mp hγ).1)
  have hs := MvPowerSeries.isPlot_mvPowerSeriesDiffeology_iff.mp (isPlot_prod_iff.mp hγ).2
  let D := {e : Fin d →₀ ℕ // e.degree ≤ α.degree}
  have hdeg : ∀ (e : D) (i : Fin d), e.1 i ≤ α.degree := fun e i ↦ by
    have hle : e.1 i ≤ e.1.degree := by
      rw [Finsupp.degree_apply e.1]
      by_cases hi : i ∈ e.1.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    exact le_trans hle e.2
  have hfin : Finite D := Finite.of_injective
    (f := fun e : D ↦ fun i : Fin d ↦ (⟨e.1 i, Nat.lt_succ_of_le (hdeg e i)⟩ : Fin (α.degree + 1)))
    fun e₁ e₂ h ↦ by ext i; exact congr_arg Fin.val (congr_fun h i)
  let _ : Fintype D := Fintype.ofFinite D
  have hpow : ∀ (i : Fin d) (k : ℕ) (e : Fin d →₀ ℕ),
      ContDiff ℝ ∞ (fun u ↦ MvPowerSeries.coeff e (((γ u).1)⁻¹ i ^ k)) := fun i k ↦ by
    induction k with
    | zero => intro e; simpa only [pow_zero] using contDiff_const
    | succ k ih => intro e; exact MvPowerSeries.CoordAuto.contDiff_coeff_mul ih (hφ i) e
  have hprod : ∀ (m : Fin d →₀ ℕ) (e : Fin d →₀ ℕ),
      ContDiff ℝ ∞ (fun u ↦ MvPowerSeries.coeff e (m.prod fun i k ↦ ((γ u).1)⁻¹ i ^ k)) :=
        fun m ↦ by
    have hfinset : ∀ (S : Finset (Fin d)) (e : Fin d →₀ ℕ),
        ContDiff ℝ ∞ (fun u ↦ MvPowerSeries.coeff e (∏ i ∈ S, ((γ u).1)⁻¹ i ^ m i)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => intro e; simpa only [Finset.prod_empty] using contDiff_const
      | insert a S ha ih =>
        intro e
        rw [show (fun u ↦ MvPowerSeries.coeff e (∏ i ∈ insert a S, ((γ u).1)⁻¹ i ^ m i)) =
            fun u ↦ MvPowerSeries.coeff e (((γ u).1)⁻¹ a ^ m a * ∏ i ∈ S, ((γ u).1)⁻¹ i ^ m i) from
          funext fun u ↦ by rw [Finset.prod_insert ha]]
        exact MvPowerSeries.CoordAuto.contDiff_coeff_mul (hpow a (m a)) ih e
    exact fun e ↦ by simpa only [Finsupp.prod] using hfinset m.support e
  have hfun : (fun u ↦ MvPowerSeries.coeff α
      (MvPowerSeries.CoordAuto.algEquivHom (γ u).1 (γ u).2)) =
      fun u ↦ ∑ e : D, MvPowerSeries.coeff e.1 (γ u).2 *
        MvPowerSeries.coeff α (e.1.prod fun i k ↦ ((γ u).1)⁻¹ i ^ k) := by
    funext u; rw [MvPowerSeries.CoordAuto.algEquivHom_apply]
    let φinv : MvPowerSeries.CoordAuto (Fin d) ℝ := (γ u).1⁻¹
    have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero
      (MvPowerSeries.CoordAuto.constantCoeff_inv (γ u).1)
    have htr : MvPowerSeries.coeff α (MvPowerSeries.subst (φinv : Fin d → _) (γ u).2) =
        MvPowerSeries.coeff α (MvPowerSeries.subst (φinv : Fin d → _)
          (((γ u).2).truncTotal (α.degree + 1) : MvPowerSeries (Fin d) ℝ)) := by
      rw [← MvPowerSeries.substAlgHom_apply hsub, ← MvPowerSeries.substAlgHom_apply hsub]
      have hmap : MvPowerSeries.substAlgHom hsub
          ((γ u).2 - (((γ u).2).truncTotal (α.degree + 1) : MvPowerSeries (Fin d) ℝ)) ∈
          MvPowerSeries.varsIdeal (Fin d) ℝ ^ (α.degree + 1) := by
        rw [MvPowerSeries.substAlgHom_apply,
          ← MvPowerSeries.CoordAuto.algEquivHom_apply (γ u).1]
        exact MvPowerSeries.CoordAuto.algEquivHom_mem_varsIdeal_pow (γ u).1
          (MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow (γ u).2 (α.degree + 1))
      have hzero := MvPowerSeries.coeff_eq_zero_of_mem_varsIdeal_pow hmap (d := α)
        (Nat.lt_succ_self _)
      rw [map_sub, map_sub, sub_eq_zero] at hzero; exact hzero
    have hpoly : (((γ u).2).truncTotal (α.degree + 1) : MvPowerSeries (Fin d) ℝ) =
        ∑ e : D, MvPowerSeries.monomial e.1 (MvPowerSeries.coeff e.1 (γ u).2) := by
      ext c; rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite, map_sum]
      simp only [MvPowerSeries.coeff_monomial]; split_ifs with hc
      · rw [Finset.sum_eq_single ⟨c, Nat.lt_succ_iff.mp hc⟩]
        · simp
        · intro b _ hbc; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hbc
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact (Finset.sum_eq_zero fun b _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Nat.lt_succ_of_le b.2) hc).symm
    change MvPowerSeries.coeff α (MvPowerSeries.subst (φinv : Fin d → _) (γ u).2) = _
    rw [htr, hpoly, ← MvPowerSeries.substAlgHom_apply hsub, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [show MvPowerSeries.monomial e.1 (MvPowerSeries.coeff e.1 (γ u).2) =
        MvPowerSeries.coeff e.1 (γ u).2 • MvPowerSeries.monomial e.1 (1 : ℝ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_monomial hsub]; simp
  change ContDiff ℝ ∞
    (fun u ↦ MvPowerSeries.coeff α (MvPowerSeries.CoordAuto.algEquivHom (γ u).1 (γ u).2))
  rw [hfun]; exact ContDiff.sum fun e _ ↦ (hs e.1).mul (hprod e.1 α)

/-- A smooth `H`-equivariant section `P|_U → ℝ[[y₁, ..., y_d]]` defining a local section of the
associated formal neighborhood `(P × ℝ[[y₁, ..., y_d]]) / H` over `U : Opens L`. -/
@[ext]
structure AssociatedFormalSection {H L T : Type*} [Group H] [DiffeologicalSpace H]
    [Diffeology.IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
    [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (U : Opens L) where
  /-- Underlying `H`-equivariant family of formal power series on `P|_U`. -/
  toFun : {p : T // P.proj p ∈ (U : Set L)} → MvPowerSeries (Fin d) ℝ
  /-- Diffeological smoothness of `toFun` into `mvPowerSeriesDiffeology (Fin d)`. -/
  dSmooth_toFun : @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
    (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) toFun
  /-- Right `H`-equivariance of `toFun` via `ρ`. -/
  equivariant : ∀ (p : {p : T // P.proj p ∈ (U : Set L)}) (h : H)
    (hp : P.proj (MulOpposite.op h • p.1) ∈ (U : Set L)),
    toFun ⟨MulOpposite.op h • p.1, hp⟩ =
      MvPowerSeries.CoordAuto.algEquivHom (ρ h⁻¹) (toFun p)

namespace AssociatedFormalSection
variable {H L T : Type*} [Group H] [DiffeologicalSpace H]
  [Diffeology.IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
  [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T] {P : Diffeology.PrincipalBundle H L T} {d : ℕ}
  {ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ} {U : Opens L}

private lemma dSmooth_pointwise_mul {f g : {p : T // P.proj p ∈ (U : Set L)} →
    MvPowerSeries (Fin d) ℝ}
    (hf : @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) f)
    (hg : @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) g) :
    @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) (fun p ↦ f p * g p) := by
  classical
  rw [MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff] at hf hg ⊢; intro α
  have hsum : ∀ S : Finset ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)),
      Diffeology.DSmooth (fun p ↦ ∑ pq ∈ S, MvPowerSeries.coeff pq.1 (f p) *
        MvPowerSeries.coeff pq.2 (g p)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using dSmooth_const
    | insert a S ha ih =>
      rw [show (fun p ↦ ∑ pq ∈ insert a S, MvPowerSeries.coeff pq.1 (f p) *
          MvPowerSeries.coeff pq.2 (g p)) =
          fun p ↦ MvPowerSeries.coeff a.1 (f p) * MvPowerSeries.coeff a.2 (g p) +
            ∑ pq ∈ S, MvPowerSeries.coeff pq.1 (f p) * MvPowerSeries.coeff pq.2 (g p) from
        funext fun p ↦ Finset.sum_insert ha]
      exact ((hf a.1).mul (hg a.2)).add ih
  rw [show (fun p ↦ MvPowerSeries.coeff α (f p * g p)) =
      fun p ↦ ∑ pq ∈ Finset.antidiagonal α, MvPowerSeries.coeff pq.1 (f p) *
        MvPowerSeries.coeff pq.2 (g p) from funext fun p ↦ MvPowerSeries.coeff_mul α (f p) (g p)]
  exact hsum (Finset.antidiagonal α)

private lemma dSmooth_pointwise_smul (r : ℝ) {f : {p : T // P.proj p ∈ (U : Set L)} →
    MvPowerSeries (Fin d) ℝ}
    (hf : @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) f) :
    @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) (fun p ↦ r • f p) := by
  rw [MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff] at hf ⊢
  intro α; simpa only [MvPowerSeries.coeff_smul, smul_eq_mul] using dSmooth_const.mul (hf α)

private lemma dSmooth_constSection (r : ℝ) :
    @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d))
      (fun _ : {p : T // P.proj p ∈ (U : Set L)} ↦ MvPowerSeries.C r) :=
  (MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff).mpr fun _ ↦ dSmooth_const

private lemma equivariant_constSection (r : ℝ) (p : {p : T // P.proj p ∈ (U : Set L)}) (h : H)
    (_hp : P.proj (MulOpposite.op h • p.1) ∈ (U : Set L)) :
    MvPowerSeries.C r = MvPowerSeries.CoordAuto.algEquivHom (ρ h⁻¹) (MvPowerSeries.C r) := by
  have hC : MvPowerSeries.C r = algebraMap ℝ (MvPowerSeries (Fin d) ℝ) r := by
    simp [MvPowerSeries.algebraMap_apply]
  rw [hC]; exact (AlgEquiv.commutes _ r).symm

instance instCommRing : CommRing (AssociatedFormalSection P ρ U) where
  add f g :=
    { toFun := fun p ↦ f.toFun p + g.toFun p
      dSmooth_toFun := (MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff).mpr fun α ↦ by
        simpa only [map_add] using
          ((MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp f.dSmooth_toFun) α).add
            ((MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp g.dSmooth_toFun) α)
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp, g.equivariant p h hp] }
  zero :=
    { toFun := fun _ ↦ 0
      dSmooth_toFun := by simpa only [map_zero] using dSmooth_constSection (0 : ℝ)
      equivariant := fun p h hp ↦ by simp }
  neg f :=
    { toFun := fun p ↦ -f.toFun p
      dSmooth_toFun := (MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff).mpr fun α ↦ by
        simpa only [map_neg] using
          ((MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp f.dSmooth_toFun) α).neg
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp] }
  sub f g :=
    { toFun := fun p ↦ f.toFun p - g.toFun p
      dSmooth_toFun := (MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff).mpr fun α ↦ by
        simpa only [map_sub] using
          ((MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp f.dSmooth_toFun) α).sub
            ((MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp g.dSmooth_toFun) α)
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp, g.equivariant p h hp] }
  nsmul n f :=
    { toFun := fun p ↦ (n : ℝ) • f.toFun p
      dSmooth_toFun := by exact dSmooth_pointwise_smul (n : ℝ) f.dSmooth_toFun
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp] }
  zsmul n f :=
    { toFun := fun p ↦ (n : ℝ) • f.toFun p
      dSmooth_toFun := by exact dSmooth_pointwise_smul (n : ℝ) f.dSmooth_toFun
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp] }
  add_assoc _ _ _ := AssociatedFormalSection.ext (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := AssociatedFormalSection.ext (funext fun _ ↦ zero_add _)
  add_zero _ := AssociatedFormalSection.ext (funext fun _ ↦ add_zero _)
  nsmul_zero _ := AssociatedFormalSection.ext (funext fun p ↦ by
    change ((0 : ℕ) : ℝ) • _ = 0; simp)
  nsmul_succ n f := AssociatedFormalSection.ext (funext fun p ↦ by
    change ((n + 1 : ℕ) : ℝ) • f.toFun p = (n : ℝ) • f.toFun p + f.toFun p
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul])
  sub_eq_add_neg _ _ := AssociatedFormalSection.ext (funext fun _ ↦ sub_eq_add_neg _ _)
  zsmul_zero' _ := AssociatedFormalSection.ext (funext fun p ↦ by
    change ((0 : ℤ) : ℝ) • _ = 0; simp)
  zsmul_succ' n f := AssociatedFormalSection.ext (funext fun p ↦ by
    change ((Int.ofNat n.succ : ℝ)) • f.toFun p = ((Int.ofNat n : ℝ)) • f.toFun p + f.toFun p
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n f := AssociatedFormalSection.ext (funext fun p ↦ by
    change ((Int.negSucc n : ℝ)) • f.toFun p = -(((n.succ : ℕ) : ℝ) • f.toFun p)
    rw [Int.cast_negSucc, Nat.cast_succ, neg_smul])
  neg_add_cancel _ := AssociatedFormalSection.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := AssociatedFormalSection.ext (funext fun _ ↦ add_comm _ _)
  mul f g :=
    { toFun := fun p ↦ f.toFun p * g.toFun p
      dSmooth_toFun := by exact dSmooth_pointwise_mul f.dSmooth_toFun g.dSmooth_toFun
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp, g.equivariant p h hp] }
  left_distrib _ _ _ := AssociatedFormalSection.ext (funext fun _ ↦ left_distrib _ _ _)
  right_distrib _ _ _ := AssociatedFormalSection.ext (funext fun _ ↦ right_distrib _ _ _)
  zero_mul _ := AssociatedFormalSection.ext (funext fun _ ↦ zero_mul _)
  mul_zero _ := AssociatedFormalSection.ext (funext fun _ ↦ mul_zero _)
  mul_assoc _ _ _ := AssociatedFormalSection.ext (funext fun _ ↦ mul_assoc _ _ _)
  one :=
    { toFun := fun _ ↦ 1
      dSmooth_toFun := by simpa only [map_one] using dSmooth_constSection (1 : ℝ)
      equivariant := fun p h hp ↦ by simp }
  one_mul _ := AssociatedFormalSection.ext (funext fun _ ↦ one_mul _)
  mul_one _ := AssociatedFormalSection.ext (funext fun _ ↦ mul_one _)
  natCast n :=
    { toFun := fun _ ↦ (n : MvPowerSeries (Fin d) ℝ)
      dSmooth_toFun := by
        rw [← map_natCast (MvPowerSeries.C : ℝ →+* MvPowerSeries (Fin d) ℝ) n]
        exact dSmooth_constSection (n : ℝ)
      equivariant := fun p h hp ↦ by
        rw [← map_natCast (MvPowerSeries.C : ℝ →+* MvPowerSeries (Fin d) ℝ) n]
        exact equivariant_constSection (n : ℝ) p h hp }
  natCast_zero := AssociatedFormalSection.ext (funext fun _ ↦ Nat.cast_zero)
  natCast_succ n := AssociatedFormalSection.ext (funext fun _ ↦ Nat.cast_succ n)
  intCast n :=
    { toFun := fun _ ↦ (n : MvPowerSeries (Fin d) ℝ)
      dSmooth_toFun := by
        rw [← map_intCast (MvPowerSeries.C : ℝ →+* MvPowerSeries (Fin d) ℝ) n]
        exact dSmooth_constSection (n : ℝ)
      equivariant := fun p h hp ↦ by
        rw [← map_intCast (MvPowerSeries.C : ℝ →+* MvPowerSeries (Fin d) ℝ) n]
        exact equivariant_constSection (n : ℝ) p h hp }
  intCast_ofNat n := AssociatedFormalSection.ext (funext fun _ ↦ Int.cast_natCast n)
  intCast_negSucc n := AssociatedFormalSection.ext (funext fun _ ↦ Int.cast_negSucc n)
  npow n f :=
    { toFun := fun p ↦ f.toFun p ^ n
      dSmooth_toFun := by
        induction n with
        | zero => simpa only [pow_zero, map_one] using dSmooth_constSection (1 : ℝ)
        | succ k ih => simpa only [pow_succ] using dSmooth_pointwise_mul ih f.dSmooth_toFun
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp] }
  npow_zero _ := AssociatedFormalSection.ext (funext fun _ ↦ pow_zero _)
  npow_succ n _ := AssociatedFormalSection.ext (funext fun _ ↦ pow_succ _ n)
  mul_comm _ _ := AssociatedFormalSection.ext (funext fun _ ↦ mul_comm _ _)

instance instAlgebra : Algebra ℝ (AssociatedFormalSection P ρ U) where
  smul r f :=
    { toFun := fun p ↦ r • f.toFun p
      dSmooth_toFun := by exact dSmooth_pointwise_smul r f.dSmooth_toFun
      equivariant := fun p h hp ↦ by simp [f.equivariant p h hp] }
  algebraMap :=
    { toFun := fun r ↦
        { toFun := fun _ ↦ MvPowerSeries.C r
          dSmooth_toFun := by exact dSmooth_constSection r
          equivariant := by exact equivariant_constSection r }
      map_one' := AssociatedFormalSection.ext (funext fun _ ↦ map_one _)
      map_mul' := fun _ _ ↦ AssociatedFormalSection.ext (funext fun _ ↦ map_mul _ _ _)
      map_zero' := AssociatedFormalSection.ext (funext fun _ ↦ map_zero _)
      map_add' := fun _ _ ↦ AssociatedFormalSection.ext (funext fun _ ↦ map_add _ _ _) }
  commutes' _ _ := AssociatedFormalSection.ext (funext fun _ ↦ Algebra.commutes _ _)
  smul_def' _ _ := AssociatedFormalSection.ext (funext fun _ ↦ Algebra.smul_def _ _)

@[simp] theorem zero_apply (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (0 : AssociatedFormalSection P ρ U).toFun p = 0 := by rfl

@[simp] theorem one_apply (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (1 : AssociatedFormalSection P ρ U).toFun p = 1 := by rfl

@[simp] theorem neg_apply (f : AssociatedFormalSection P ρ U)
    (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (-f).toFun p = -f.toFun p := by rfl

@[simp] theorem sub_apply (f g : AssociatedFormalSection P ρ U)
    (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (f - g).toFun p = f.toFun p - g.toFun p := by rfl

@[simp] theorem add_apply (f g : AssociatedFormalSection P ρ U)
    (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (f + g).toFun p = f.toFun p + g.toFun p := by rfl

@[simp] theorem mul_apply (f g : AssociatedFormalSection P ρ U)
    (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (f * g).toFun p = f.toFun p * g.toFun p := by rfl

@[simp] theorem smul_apply (r : ℝ) (f : AssociatedFormalSection P ρ U)
    (p : {p : T // P.proj p ∈ (U : Set L)}) : (r • f).toFun p = r • f.toFun p := by rfl

@[simp] theorem algebraMap_apply (r : ℝ) (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (algebraMap ℝ (AssociatedFormalSection P ρ U) r).toFun p = MvPowerSeries.C r := by rfl
end AssociatedFormalSection

private lemma constantCoeff_coordAuto_algEquivHom {d : ℕ}
    (φ : MvPowerSeries.CoordAuto (Fin d) ℝ) (s : MvPowerSeries (Fin d) ℝ) :
    MvPowerSeries.constantCoeff (MvPowerSeries.CoordAuto.algEquivHom φ s) =
      MvPowerSeries.constantCoeff s := by
  have hdiff : s - MvPowerSeries.C (MvPowerSeries.constantCoeff s) ∈
      MvPowerSeries.varsIdeal (Fin d) ℝ ^ 1 := by
    rw [MvPowerSeries.mem_varsIdeal_pow_iff]; intro α hα
    have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (Nat.lt_one_iff.mp hα)
    subst hα0; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  have hmap := MvPowerSeries.CoordAuto.algEquivHom_mem_varsIdeal_pow φ hdiff
  have hC : MvPowerSeries.C (MvPowerSeries.constantCoeff s) =
      algebraMap ℝ (MvPowerSeries (Fin d) ℝ) (MvPowerSeries.constantCoeff s) := by
    simp [MvPowerSeries.algebraMap_apply]
  rw [map_sub, hC, AlgEquiv.commutes, ← hC, MvPowerSeries.mem_varsIdeal_pow_iff] at hmap
  have h0 := hmap 0 (by simp)
  rw [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_C,
    sub_eq_zero] at h0
  exact h0

private lemma isContMDiffCompatible_opens {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L] (U : Opens L) :
    TauCeti.IsContMDiffCompatible E U where
  isPlot_iff {n} {p} := by
    rw [isPlot_subtype_iff, TauCeti.isPlot_iff_contMDiff]
    exact ⟨fun h x ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (H := EuclideanSpace ℝ (Fin n)) (H' := E) (f := p) Set.univ x).mp (h x),
      fun h x ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (H := EuclideanSpace ℝ (Fin n)) (H' := E) (f := p) Set.univ x).mpr (h x)⟩

private lemma constantCoeff_eq_of_proj_eq {H L T : Type*} [Group H] [DiffeologicalSpace H]
    [Diffeology.IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
    [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T] {P : Diffeology.PrincipalBundle H L T} {d : ℕ}
    {ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ} {U : Opens L}
    (f : AssociatedFormalSection P ρ U) (p q : {p : T // P.proj p ∈ (U : Set L)})
    (hpq : P.proj p.1 = P.proj q.1) :
    MvPowerSeries.constantCoeff (f.toFun p) = MvPowerSeries.constantCoeff (f.toFun q) := by
  have hsmul := P.smul_division hpq.symm
  have heq : p = ⟨MulOpposite.op (P.division hpq.symm) • q.1, by rw [hsmul]; exact p.2⟩ :=
    Subtype.ext hsmul.symm
  rw [heq, f.equivariant, constantCoeff_coordAuto_algEquivHom]

private def associatedAlgFamily {L : Type uL} [TopologicalSpace L] [DiffeologicalSpace L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) : AlgFamily.{uT, uL} L where
  carrier U := AssociatedFormalSection P ρ U
  commRing _ := inferInstance
  algebra _ := inferInstance

private def associatedSectionRestrict {H L T : Type*} [Group H] [DiffeologicalSpace H]
    [Diffeology.IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
    [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T] (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) {U V : Opens L} (hVU : V ≤ U) :
    AssociatedFormalSection P ρ U →ₐ[ℝ] AssociatedFormalSection P ρ V where
  toFun f :=
    { toFun := fun p ↦ f.toFun ⟨p.1, hVU p.2⟩
      dSmooth_toFun := by
        let _ : DiffeologicalSpace (MvPowerSeries (Fin d) ℝ) :=
          MvPowerSeries.mvPowerSeriesDiffeology (Fin d)
        exact f.dSmooth_toFun.comp
          (dSmooth_subtype_val.subtype_mk
            fun p : {p : T // P.proj p ∈ (V : Set L)} ↦ hVU p.2)
      equivariant := fun p h hp ↦ f.equivariant ⟨p.1, hVU p.2⟩ h (hVU hp) }
  map_one' := by ext p; simp
  map_mul' _ _ := by ext p; simp
  map_zero' := by ext p; simp
  map_add' _ _ := by ext p; simp
  commutes' _ := by ext p; simp

private def associatedSectionAug {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (U : Opens L) :
    AssociatedFormalSection P ρ U →ₐ[ℝ] C^∞⟮𝓘(ℝ, E), U; ℝ⟯ where
  toFun f :=
    ⟨fun x ↦ MvPowerSeries.constantCoeff
        (f.toFun ⟨(P.surjective_proj x.1).choose,
          by rw [(P.surjective_proj x.1).choose_spec]; exact x.2⟩), by
      have : TauCeti.IsContMDiffCompatible E U := isContMDiffCompatible_opens U
      rw [← TauCeti.dSmooth_iff_contMDiff, (P.isSubduction_proj.restrictPreimage U).dSmooth_iff]
      have hcomp : (fun x : U ↦ MvPowerSeries.constantCoeff
          (f.toFun ⟨(P.surjective_proj x.1).choose,
            by rw [(P.surjective_proj x.1).choose_spec]; exact x.2⟩)) ∘
          (U : Set L).restrictPreimage P.proj =
          fun p ↦ MvPowerSeries.coeff 0 (f.toFun p) := funext fun p ↦
        (constantCoeff_eq_of_proj_eq f _ p (P.surjective_proj (P.proj p.1)).choose_spec).trans
          (MvPowerSeries.coeff_zero_eq_constantCoeff_apply _).symm
      rw [hcomp]; exact (MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp f.dSmooth_toFun) 0⟩
  map_one' := by ext x; simp
  map_mul' f g := by ext x; exact map_mul MvPowerSeries.constantCoeff _ _
  map_zero' := by ext x; simp
  map_add' f g := by ext x; exact map_add MvPowerSeries.constantCoeff _ _
  commutes' r := by ext x; simp [ContMDiffMap.algebraMap_apply]

private def associatedRes {L : Type uL} [TopologicalSpace L] [DiffeologicalSpace L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) {U V : Opens L} (hVU : V ≤ U) :
    (associatedAlgFamily P ρ).Section U →ₐ[ℝ] (associatedAlgFamily P ρ).Section V where
  toFun f := ⟨associatedSectionRestrict P ρ hVU f.val⟩
  map_one' := AlgFamily.Section.ext (AssociatedFormalSection.ext rfl)
  map_mul' _ _ := AlgFamily.Section.ext (AssociatedFormalSection.ext rfl)
  map_zero' := AlgFamily.Section.ext (AssociatedFormalSection.ext rfl)
  map_add' _ _ := AlgFamily.Section.ext (AssociatedFormalSection.ext rfl)
  commutes' _ := AlgFamily.Section.ext (AssociatedFormalSection.ext rfl)

private def associatedAug {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (U : Opens L) :
    (associatedAlgFamily P ρ).Section U →ₐ[ℝ] C^∞⟮𝓘(ℝ, E), U; ℝ⟯ where
  toFun f := associatedSectionAug P ρ U f.val
  map_one' := (associatedSectionAug P ρ U).map_one
  map_mul' f g :=
    (associatedSectionAug P ρ U).map_mul
      (f.val : AssociatedFormalSection P ρ U) (g.val : AssociatedFormalSection P ρ U)
  map_zero' := (associatedSectionAug P ρ U).map_zero
  map_add' f g :=
    (associatedSectionAug P ρ U).map_add
      (f.val : AssociatedFormalSection P ρ U) (g.val : AssociatedFormalSection P ρ U)
  commutes' r := (associatedSectionAug P ρ U).commutes r

private lemma associated_gluing {L : Type uL} [TopologicalSpace L] [DiffeologicalSpace L]
    [_root_.Diffeology.IsDTopologyCompatible L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) {W : Opens L} (S : Set (Opens L))
    (hSW : ∀ U ∈ S, U ≤ W) (hcov : W ≤ sSup S)
    (s : ∀ U : S, (associatedAlgFamily P ρ).Section U.1)
    (hcompat : ∀ U V : S,
      associatedRes P ρ (inf_le_left : U.1 ⊓ V.1 ≤ U.1) (s U) =
        associatedRes P ρ (inf_le_right : U.1 ⊓ V.1 ≤ V.1) (s V)) :
    ∃ f : (associatedAlgFamily P ρ).Section W,
      ∀ U : S, associatedRes P ρ (hSW U.1 U.2) f = s U := by
  classical
  have hex : ∀ p : {p : T // P.proj p ∈ (W : Set L)}, ∃ U : S, P.proj p.1 ∈ (U.1 : Set L) :=
    fun p ↦ by rcases Opens.mem_sSup.mp (hcov p.2) with ⟨U, hUS, hpU⟩; exact ⟨⟨U, hUS⟩, hpU⟩
  let toFun : {p : T // P.proj p ∈ (W : Set L)} → MvPowerSeries (Fin d) ℝ :=
    fun p ↦ (s (Classical.choose (hex p))).val.toFun ⟨p.1, Classical.choose_spec (hex p)⟩
  have hval_eq : ∀ (U : S) (p : {p : T // P.proj p ∈ (W : Set L)})
      (hp : P.proj p.1 ∈ (U.1 : Set L)), toFun p = (s U).val.toFun ⟨p.1, hp⟩ := fun U p hp ↦
    congr_arg (fun x ↦ x.val.toFun ⟨p.1, ⟨Classical.choose_spec (hex p), hp⟩⟩)
      (hcompat (Classical.choose (hex p)) U)
  have hdSmooth : @Diffeology.DSmooth _ (MvPowerSeries (Fin d) ℝ) _
      (MvPowerSeries.mvPowerSeriesDiffeology (Fin d)) toFun := by
    rw [MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff]; intro α n γ hγ
    refine DiffeologicalSpace.locality fun z₀ ↦ ?_; obtain ⟨U, hpU⟩ := hex (γ z₀)
    have hU_dopen : IsOpen[dTopology] (U.1 : Set L) :=
      (_root_.Diffeology.IsDTopologyCompatible.dTop_eq L) ▸ U.1.isOpen
    refine ⟨(fun z ↦ P.proj (γ z).1) ⁻¹' (U.1 : Set L),
      isOpen_iff_preimages_plots.mp hU_dopen n _
        (P.dSmooth_proj n _ (isPlot_subtype_iff.mp hγ)), hpU, fun {m} f hf hs ↦ ?_⟩
    have hsub_plot : Diffeology.IsPlot
        (fun y ↦ (⟨(γ (f y)).1, hf y⟩ : {p : T // P.proj p ∈ (U.1 : Set L)})) :=
      isPlot_subtype_iff.mpr (DiffeologicalSpace.plot_reparam (isPlot_subtype_iff.mp hγ) hs)
    change (fun y ↦ MvPowerSeries.coeff α (toFun (γ (f y)))) ∈ DiffeologicalSpace.plots m
    rw [show (fun y ↦ MvPowerSeries.coeff α (toFun (γ (f y)))) =
        fun y ↦ MvPowerSeries.coeff α ((s U).val.toFun ⟨(γ (f y)).1, hf y⟩) from
      funext fun y ↦ congr_arg (MvPowerSeries.coeff α) (hval_eq U (γ (f y)) (hf y))]
    exact (MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp
      (s U).val.dSmooth_toFun) α m _ hsub_plot
  refine ⟨⟨⟨toFun, hdSmooth, fun p h hp ↦ by
      obtain ⟨U, hpU⟩ := hex p
      have hpU' : P.proj (MulOpposite.op h • p.1) ∈ (U.1 : Set L) := by
        rw [P.proj_smul]; exact hpU
      rw [hval_eq U ⟨MulOpposite.op h • p.1, hp⟩ hpU', hval_eq U p hpU]
      exact (s U).val.equivariant ⟨p.1, hpU⟩ h hpU'⟩⟩, fun U ↦ ?_⟩
  refine AlgFamily.Section.ext (AssociatedFormalSection.ext (funext fun p ↦ ?_))
  exact hval_eq U ⟨p.1, hSW U.1 U.2 p.2⟩ p.2

private lemma associated_ker_aug {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (U : Opens L) :
    RingHom.ker (associatedAug P ρ U).toRingHom =
      { carrier := {f : (associatedAlgFamily P ρ).Section U |
          ∀ p, (f.val : AssociatedFormalSection P ρ U).toFun p ∈
            MvPowerSeries.varsIdeal (Fin d) ℝ ^ 1}
        zero_mem' := fun _ ↦ (MvPowerSeries.varsIdeal (Fin d) ℝ ^ 1).zero_mem
        add_mem' := fun ha hb p ↦ (MvPowerSeries.varsIdeal (Fin d) ℝ ^ 1).add_mem (ha p) (hb p)
        smul_mem' := fun c _ hf p ↦ by
          change (c.val : AssociatedFormalSection P ρ U).toFun p * _ ∈ _
          exact Ideal.mul_mem_left _ ((c.val : AssociatedFormalSection P ρ U).toFun p) (hf p) }
            := by
  ext f; rw [RingHom.mem_ker]
  change associatedSectionAug P ρ U f.val = 0 ↔
    ∀ p, (f.val : AssociatedFormalSection P ρ U).toFun p ∈ MvPowerSeries.varsIdeal (Fin d) ℝ ^ 1
  constructor
  · intro h p; rw [MvPowerSeries.mem_varsIdeal_pow_iff]; intro α hα
    have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (Nat.lt_one_iff.mp hα)
    subst hα0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact (constantCoeff_eq_of_proj_eq (f.val : AssociatedFormalSection P ρ U) _ p
      (P.surjective_proj (P.proj p.1)).choose_spec).symm.trans
      (DFunLike.congr_fun h ⟨P.proj p.1, p.2⟩)
  · intro hf; ext x
    have hmem := hf ⟨(P.surjective_proj x.1).choose,
      by rw [(P.surjective_proj x.1).choose_spec]; exact x.2⟩
    rw [MvPowerSeries.mem_varsIdeal_pow_iff] at hmem
    have h0 := hmem 0 (by simp)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff] at h0; exact h0

private lemma associated_aug_surjective {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (U : Opens L) :
    Function.Surjective (associatedAug P ρ U) := fun g ↦ by
  have : TauCeti.IsContMDiffCompatible E U := isContMDiffCompatible_opens U
  refine ⟨⟨⟨fun p ↦ MvPowerSeries.C (g ⟨P.proj p.1, p.2⟩), by
      rw [MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff]; intro α
      by_cases hα : α = 0
      · subst hα
        rw [show (fun p : {p : T // P.proj p ∈ (U : Set L)} ↦
            MvPowerSeries.coeff 0 (MvPowerSeries.C (g ⟨P.proj p.1, p.2⟩))) =
            fun p ↦ g ⟨P.proj p.1, p.2⟩ from funext fun p ↦ MvPowerSeries.coeff_zero_C _]
        exact (TauCeti.dSmooth_iff_contMDiff.mpr g.contMDiff).comp
          ((P.dSmooth_proj.comp dSmooth_subtype_val).subtype_mk _)
      · rw [show (fun p : {p : T // P.proj p ∈ (U : Set L)} ↦
            MvPowerSeries.coeff α (MvPowerSeries.C (g ⟨P.proj p.1, p.2⟩))) = fun _ ↦ 0 from
          funext fun p ↦ by simp [MvPowerSeries.coeff_C, hα]]
        exact dSmooth_const, fun p h hp ↦ by
      have hproj : (⟨P.proj (MulOpposite.op h • p.1), hp⟩ : U) = ⟨P.proj p.1, p.2⟩ :=
        Subtype.ext (P.proj_smul p.1 h)
      have hC : MvPowerSeries.C (g ⟨P.proj p.1, p.2⟩) =
          algebraMap ℝ (MvPowerSeries (Fin d) ℝ) (g ⟨P.proj p.1, p.2⟩) := by
        simp [MvPowerSeries.algebraMap_apply]
      rw [hproj, hC, AlgEquiv.commutes]⟩⟩, ?_⟩
  ext x
  change MvPowerSeries.constantCoeff (MvPowerSeries.C (σ := Fin d)
    (g ⟨P.proj (P.surjective_proj x.1).choose,
      by rw [(P.surjective_proj x.1).choose_spec]; exact x.2⟩)) = g x
  rw [MvPowerSeries.constantCoeff_C]; congr 1
  exact Subtype.ext (P.surjective_proj x.1).choose_spec

private def associatedAugSheaf {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) :
    AugmentedFilteredAlgSheaf.{uT, uE, uE, uL} 𝓘(ℝ, E) L where
  toAlgFamily := associatedAlgFamily P ρ
  res hVU := associatedRes P ρ hVU
  res_refl U := by ext f; rfl
  res_comp hWV hVU := by ext f; rfl
  locality S hSW hcov f g hfg := by
    refine AlgFamily.Section.ext (AssociatedFormalSection.ext (funext fun p ↦ ?_))
    rcases Opens.mem_sSup.mp (hcov p.2) with ⟨U, hUS, hpU⟩
    exact congr_arg (fun s ↦ (s.val : AssociatedFormalSection P ρ U).toFun ⟨p.1, hpU⟩) (hfg U hUS)
  gluing := associated_gluing P ρ
  fil U k :=
    { carrier := {f | ∀ p, (f.val : AssociatedFormalSection P ρ U).toFun p ∈
        MvPowerSeries.varsIdeal (Fin d) ℝ ^ k}
      zero_mem' := fun _ ↦ (MvPowerSeries.varsIdeal (Fin d) ℝ ^ k).zero_mem
      add_mem' := fun ha hb p ↦ (MvPowerSeries.varsIdeal (Fin d) ℝ ^ k).add_mem (ha p) (hb p)
      smul_mem' := fun c _ hf p ↦ by
        change (c.val : AssociatedFormalSection P ρ U).toFun p * _ ∈ _
        exact Ideal.mul_mem_left _ ((c.val : AssociatedFormalSection P ρ U).toFun p) (hf p) }
  fil_zero U := by ext f; simp [pow_zero]
  fil_antitone U j k hjk f hf p := Ideal.pow_le_pow_right hjk (hf p)
  fil_mul U j k := by
    rw [Ideal.mul_le]; intro f hf g hg p; rw [pow_add]
    change (f.val : AssociatedFormalSection P ρ U).toFun p *
        (g.val : AssociatedFormalSection P ρ U).toFun p ∈ _
    exact Ideal.mul_mem_mul (hf p) (hg p)
  res_mem_fil hVU k f hf p := hf ⟨p.1, hVU p.2⟩
  aug U := associatedAug P ρ U
  aug_res hVU f := by ext x; rw [smoothRestrict_apply]; rfl
  ker_aug U := associated_ker_aug P ρ U
  aug_surjective U := associated_aug_surjective P ρ U

private lemma coeff_mul_apply {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Type uL} [TopologicalSpace L] [ChartedSpace E L] {d : ℕ} {V : Opens L}
    (h₁ h₂ : MvPowerSeries (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (α : Fin d →₀ ℕ) (y : V) :
    MvPowerSeries.coeff α (h₁ * h₂) y =
      ∑ pq ∈ Finset.antidiagonal α,
        MvPowerSeries.coeff pq.1 h₁ y * MvPowerSeries.coeff pq.2 h₂ y := by
  rw [MvPowerSeries.coeff_mul, ← evalAt_apply 𝓘(ℝ, E) L y, map_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [map_mul, evalAt_apply, evalAt_apply]

private lemma coeff_add_apply {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Type uL} [TopologicalSpace L] [ChartedSpace E L] {d : ℕ} {V : Opens L}
    (h₁ h₂ : MvPowerSeries (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (α : Fin d →₀ ℕ) (y : V) :
    MvPowerSeries.coeff α (h₁ + h₂) y =
      MvPowerSeries.coeff α h₁ y + MvPowerSeries.coeff α h₂ y := by
  rw [map_add, ← evalAt_apply 𝓘(ℝ, E) L y, map_add, evalAt_apply, evalAt_apply]

private def associatedLocalTrivToFun {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ)
    (τ : Diffeology.PrincipalLocalTriv H L T P.proj) {V : Opens L}
    (hV : V ≤ ⟨τ.baseSet, (_root_.Diffeology.IsDTopologyCompatible.dTop_eq L) ▸ τ.isOpen_baseSet⟩)
    (f : AssociatedFormalSection P ρ V) : MvPowerSeries (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯ := fun α ↦
  ⟨fun y ↦ MvPowerSeries.coeff α
      (f.toFun ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩), by
    have : TauCeti.IsContMDiffCompatible E V := isContMDiffCompatible_opens V
    have hsV_smooth : Diffeology.DSmooth (fun y : V ↦ τ.sectionAt ⟨y.1, hV y.2⟩) :=
      τ.dSmooth_sectionAt.comp (dSmooth_subtype_val.subtype_mk fun y ↦ hV y.2)
    rw [← TauCeti.dSmooth_iff_contMDiff]
    exact ((MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff.mp f.dSmooth_toFun) α).comp
      (hsV_smooth.subtype_mk fun y ↦ by rw [τ.proj_sectionAt]; exact y.2)⟩

private def associatedLocalTrivInvFun {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (hρ : Diffeology.DSmooth ρ)
    (τ : Diffeology.PrincipalLocalTriv H L T P.proj) {V : Opens L}
    (hV : V ≤ ⟨τ.baseSet, (_root_.Diffeology.IsDTopologyCompatible.dTop_eq L) ▸ τ.isOpen_baseSet⟩)
    (F : MvPowerSeries (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯) : AssociatedFormalSection P ρ V :=
  let sV : V → T := fun y ↦ τ.sectionAt ⟨y.1, hV y.2⟩
  let hsV_proj : ∀ y : V, P.proj (sV y) = y.1 := fun y ↦ τ.proj_sectionAt ⟨y.1, hV y.2⟩
  let gCoord : {p : T // P.proj p ∈ (V : Set L)} → H := fun p ↦
    P.division (hsV_proj ⟨P.proj p.1, p.2⟩ : P.proj (sV ⟨P.proj p.1, p.2⟩) = P.proj p.1)
  { toFun := fun p ↦ MvPowerSeries.CoordAuto.algEquivHom (ρ (gCoord p)⁻¹)
      (mvPowerSeriesEvalAt 𝓘(ℝ, E) L d ⟨P.proj p.1, p.2⟩ F)
    dSmooth_toFun := by
      have : TauCeti.IsContMDiffCompatible E V := isContMDiffCompatible_opens V
      have hsV_smooth : Diffeology.DSmooth sV :=
        τ.dSmooth_sectionAt.comp (dSmooth_subtype_val.subtype_mk fun y ↦ hV y.2)
      have hgCoord_smooth : Diffeology.DSmooth gCoord :=
        P.dSmooth_division.comp
          (((hsV_smooth.comp ((P.dSmooth_proj.comp dSmooth_subtype_val).subtype_mk
              fun p ↦ p.2)).prodMk dSmooth_subtype_val).subtype_mk
            fun p ↦ hsV_proj ⟨P.proj p.1, p.2⟩)
      let _ : DiffeologicalSpace (MvPowerSeries (Fin d) ℝ) :=
        MvPowerSeries.mvPowerSeriesDiffeology (Fin d)
      have heval_smooth : Diffeology.DSmooth
          (fun p : {p : T // P.proj p ∈ (V : Set L)} ↦
            mvPowerSeriesEvalAt 𝓘(ℝ, E) L d ⟨P.proj p.1, p.2⟩ F) := by
        rw [MvPowerSeries.dSmooth_mvPowerSeriesDiffeology_iff]; intro α
        rw [show (fun p : {p : T // P.proj p ∈ (V : Set L)} ↦
            MvPowerSeries.coeff α (mvPowerSeriesEvalAt 𝓘(ℝ, E) L d ⟨P.proj p.1, p.2⟩ F)) =
            ⇑(MvPowerSeries.coeff α F) ∘
              (fun p : {p : T // P.proj p ∈ (V : Set L)} ↦ (⟨P.proj p.1, p.2⟩ : V)) from
          funext fun p ↦ coeff_mvPowerSeriesEvalAt 𝓘(ℝ, E) L d ⟨P.proj p.1, p.2⟩ α F]
        exact (TauCeti.dSmooth_iff_contMDiff.mpr (MvPowerSeries.coeff α F).contMDiff).comp
          ((P.dSmooth_proj.comp dSmooth_subtype_val).subtype_mk _)
      exact dSmooth_coordAuto_algEquivHom.comp ((hρ.comp hgCoord_smooth.inv).prodMk heval_smooth)
    equivariant := fun p h hp ↦ by
      have hy_eq : (⟨P.proj (MulOpposite.op h • p.1), hp⟩ : V) = ⟨P.proj p.1, p.2⟩ :=
        Subtype.ext (P.proj_smul p.1 h)
      have hg_eq : gCoord ⟨MulOpposite.op h • p.1, hp⟩ = gCoord p * h := by
        symm
        rw [P.eq_division_iff, MulOpposite.op_mul, mul_smul, hy_eq, P.smul_division]
      rw [hg_eq, hy_eq, mul_inv_rev, map_mul, map_mul, AlgEquiv.mul_apply] }

private def associatedLocalTrivSectionEquiv {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (hρ : Diffeology.DSmooth ρ)
    (τ : Diffeology.PrincipalLocalTriv H L T P.proj) {V : Opens L}
    (hV : V ≤ ⟨τ.baseSet, (_root_.Diffeology.IsDTopologyCompatible.dTop_eq L) ▸ τ.isOpen_baseSet⟩) :
    AssociatedFormalSection P ρ V ≃ₐ[ℝ] MvPowerSeries (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯ where
  toFun := associatedLocalTrivToFun P ρ τ hV
  invFun := associatedLocalTrivInvFun P ρ hρ τ hV
  left_inv f := by
    ext p α
    let sV : V → T := fun y ↦ τ.sectionAt ⟨y.1, hV y.2⟩
    have hsV_proj : ∀ y : V, P.proj (sV y) = y.1 := fun y ↦ τ.proj_sectionAt ⟨y.1, hV y.2⟩
    let g := P.division (hsV_proj ⟨P.proj p.1, p.2⟩)
    have hsmul : MulOpposite.op g • sV ⟨P.proj p.1, p.2⟩ = p.1 := P.smul_division _
    have hp_eq : p = ⟨MulOpposite.op g • sV ⟨P.proj p.1, p.2⟩, by rw [hsmul]; exact p.2⟩ :=
      Subtype.ext hsmul.symm
    have heval : mvPowerSeriesEvalAt 𝓘(ℝ, E) L d ⟨P.proj p.1, p.2⟩
        (associatedLocalTrivToFun P ρ τ hV f) =
        f.toFun ⟨sV ⟨P.proj p.1, p.2⟩, by rw [hsV_proj]; exact p.2⟩ := by
      ext β; rw [coeff_mvPowerSeriesEvalAt]; rfl
    have hrhs : f.toFun p = MvPowerSeries.CoordAuto.algEquivHom (ρ g⁻¹)
        (f.toFun ⟨sV ⟨P.proj p.1, p.2⟩, by rw [hsV_proj]; exact p.2⟩) := by
      conv_lhs => rw [hp_eq]
      exact f.equivariant ⟨sV ⟨P.proj p.1, p.2⟩, by rw [hsV_proj]; exact p.2⟩ g
        (by rw [hsmul]; exact p.2)
    change MvPowerSeries.coeff α (MvPowerSeries.CoordAuto.algEquivHom (ρ g⁻¹)
      (mvPowerSeriesEvalAt 𝓘(ℝ, E) L d ⟨P.proj p.1, p.2⟩
        (associatedLocalTrivToFun P ρ τ hV f))) = MvPowerSeries.coeff α (f.toFun p)
    rw [heval, hrhs]
  right_inv F := by
    ext α y
    let sV : V → T := fun y ↦ τ.sectionAt ⟨y.1, hV y.2⟩
    have hsV_proj : ∀ y : V, P.proj (sV y) = y.1 := fun y ↦ τ.proj_sectionAt ⟨y.1, hV y.2⟩
    change MvPowerSeries.coeff α (MvPowerSeries.CoordAuto.algEquivHom
      (ρ (P.division (hsV_proj ⟨P.proj (sV y), by rw [hsV_proj]; exact y.2⟩))⁻¹)
      (mvPowerSeriesEvalAt 𝓘(ℝ, E) L d
        ⟨P.proj (sV y), by rw [hsV_proj]; exact y.2⟩ F)) = MvPowerSeries.coeff α F y
    have hg1 : P.division (hsV_proj ⟨P.proj (sV y), by rw [hsV_proj]; exact y.2⟩) = 1 := by
      symm; rw [P.eq_division_iff]
      simp only [MulOpposite.op_one, one_smul]
      congr 1; exact Subtype.ext (hsV_proj y)
    have hy_eq : (⟨P.proj (sV y), by rw [hsV_proj]; exact y.2⟩ : V) = y :=
      Subtype.ext (hsV_proj y)
    rw [hg1, hy_eq, inv_one, map_one, map_one]
    change MvPowerSeries.coeff α (mvPowerSeriesEvalAt 𝓘(ℝ, E) L d y F) =
      MvPowerSeries.coeff α F y
    exact coeff_mvPowerSeriesEvalAt 𝓘(ℝ, E) L d y α F
  map_mul' f g := by
    ext α y
    rw [coeff_mul_apply (associatedLocalTrivToFun P ρ τ hV f)
      (associatedLocalTrivToFun P ρ τ hV g) α y]
    change MvPowerSeries.coeff α
        (f.toFun ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩ *
          g.toFun ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩) = _
    rw [MvPowerSeries.coeff_mul]; rfl
  map_add' f g := by
    ext α y
    rw [coeff_add_apply (associatedLocalTrivToFun P ρ τ hV f)
      (associatedLocalTrivToFun P ρ τ hV g) α y]
    change MvPowerSeries.coeff α
        (f.toFun ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩ +
          g.toFun ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩) = _
    rw [map_add]; rfl
  commutes' r := by
    ext α y
    change MvPowerSeries.coeff α (algebraMap ℝ (MvPowerSeries (Fin d) ℝ) r) =
      MvPowerSeries.coeff α (algebraMap ℝ (MvPowerSeries (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯) r) y
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
    split_ifs <;> simp [ContMDiffMap.algebraMap_apply]

private lemma associatedLocalTrivSectionEquiv_coeff {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (hρ : Diffeology.DSmooth ρ)
    (τ : Diffeology.PrincipalLocalTriv H L T P.proj) {V : Opens L}
    (hV : V ≤ ⟨τ.baseSet, (_root_.Diffeology.IsDTopologyCompatible.dTop_eq L) ▸ τ.isOpen_baseSet⟩)
    (f : AssociatedFormalSection P ρ V) (α : Fin d →₀ ℕ) (y : V) :
    MvPowerSeries.coeff α (associatedLocalTrivSectionEquiv P ρ hρ τ hV f) y =
      MvPowerSeries.coeff α
        (f.toFun ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩) := rfl

private lemma associated_localTriv {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (hρ : Diffeology.DSmooth ρ) (x : L) :
    ∃ U : Opens L, x ∈ U ∧ Nonempty (LocalTriv (associatedAugSheaf P ρ) d U) := by
  obtain ⟨τ, hx⟩ := P.localTriv x
  refine ⟨⟨τ.baseSet, (_root_.Diffeology.IsDTopologyCompatible.dTop_eq L) ▸
    τ.isOpen_baseSet⟩, hx, ⟨?_⟩⟩
  refine
    { equiv := fun {V} hV ↦
        { toFun := fun f ↦ associatedLocalTrivSectionEquiv P ρ hρ τ hV f.val
          invFun := fun F ↦ ⟨(associatedLocalTrivSectionEquiv P ρ hρ τ hV).symm F⟩
          left_inv := fun f ↦ AlgFamily.Section.ext
            ((associatedLocalTrivSectionEquiv P ρ hρ τ hV).left_inv f.val)
          right_inv := fun F ↦
            (associatedLocalTrivSectionEquiv P ρ hρ τ hV).right_inv F
          map_mul' := fun f g ↦ (associatedLocalTrivSectionEquiv P ρ hρ τ hV).map_mul
            (f.val : AssociatedFormalSection P ρ V) (g.val : AssociatedFormalSection P ρ V)
          map_add' := fun f g ↦ (associatedLocalTrivSectionEquiv P ρ hρ τ hV).map_add
            (f.val : AssociatedFormalSection P ρ V) (g.val : AssociatedFormalSection P ρ V)
          commutes' := fun r ↦ by
            change associatedLocalTrivSectionEquiv P ρ hρ τ hV
                (algebraMap ℝ (AssociatedFormalSection P ρ V) r) = _
            exact (associatedLocalTrivSectionEquiv P ρ hρ τ hV).commutes r }
      natural := fun hWV hVU f ↦ by
        ext α y; rw [coeff_mvPowerSeriesRestrict, smoothRestrict_apply]; rfl
      map_fil := fun {V} hV k f ↦ by
        let f' : AssociatedFormalSection P ρ V := f.val
        change (∀ p : {p : T // P.proj p ∈ (V : Set L)},
            f'.toFun p ∈ MvPowerSeries.varsIdeal (Fin d) ℝ ^ k) ↔
          associatedLocalTrivSectionEquiv P ρ hρ τ hV f' ∈
            MvPowerSeries.varsIdeal (Fin d) C^∞⟮𝓘(ℝ, E), V; ℝ⟯ ^ k
        rw [MvPowerSeries.mem_varsIdeal_pow_iff]; constructor
        · intro hf α hα; ext y
          rw [associatedLocalTrivSectionEquiv_coeff]
          exact (MvPowerSeries.mem_varsIdeal_pow_iff.mp
            (hf ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩)) α hα
        · intro hF p; rw [MvPowerSeries.mem_varsIdeal_pow_iff]; intro α hα
          let y : V := ⟨P.proj p.1, p.2⟩
          let sV : T := τ.sectionAt ⟨y.1, hV y.2⟩
          have hsV_proj : P.proj sV = y.1 := τ.proj_sectionAt ⟨y.1, hV y.2⟩
          have hsmul : MulOpposite.op (P.division hsV_proj) • sV = p.1 := P.smul_division _
          have hp_eq : p = ⟨MulOpposite.op (P.division hsV_proj) • sV,
              by rw [hsmul]; exact p.2⟩ := Subtype.ext hsmul.symm
          rw [hp_eq, f'.equivariant ⟨sV, by rw [hsV_proj]; exact y.2⟩ (P.division hsV_proj)
            (by rw [hsmul]; exact p.2)]
          have hmem_y : f'.toFun ⟨sV, by rw [hsV_proj]; exact y.2⟩ ∈
              MvPowerSeries.varsIdeal (Fin d) ℝ ^ k :=
            MvPowerSeries.mem_varsIdeal_pow_iff.mpr fun β hβ ↦
              (associatedLocalTrivSectionEquiv_coeff P ρ hρ τ hV f' β y).symm.trans
                (DFunLike.congr_fun (hF β hβ) y)
          exact (MvPowerSeries.mem_varsIdeal_pow_iff.mp
            (MvPowerSeries.CoordAuto.algEquivHom_mem_varsIdeal_pow
              (ρ (P.division hsV_proj)⁻¹) hmem_y)) α hα
      map_aug := fun {V} hV f ↦ by
        ext y
        change MvPowerSeries.coeff 0 ((f.val : AssociatedFormalSection P ρ V).toFun
            ⟨τ.sectionAt ⟨y.1, hV y.2⟩, by rw [τ.proj_sectionAt]; exact y.2⟩) =
          MvPowerSeries.constantCoeff ((f.val : AssociatedFormalSection P ρ V).toFun
            ⟨(P.surjective_proj y.1).choose,
              by rw [(P.surjective_proj y.1).choose_spec]; exact y.2⟩)
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
        exact constantCoeff_eq_of_proj_eq (f.val : AssociatedFormalSection P ρ V) _ _
          ((τ.proj_sectionAt ⟨y.1, hV y.2⟩).trans (P.surjective_proj y.1).choose_spec.symm) }

/-- The **associated formal neighborhood** `(P × ℝ[[y₁, ..., y_d]]) / H` of codimension `d` along
a smooth manifold `L`. -/
def associatedFormalNeighborhood {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
    {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
    {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
    (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (hρ : Diffeology.DSmooth ρ) :
    FormalNeighborhood 𝓘(ℝ, E) L d where
  toAugmentedFilteredAlgSheaf := associatedAugSheaf P ρ
  localTriv := associated_localTriv P ρ hρ

section AssociatedFormalNeighborhoodAPI

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Type uL} [TopologicalSpace L] [ChartedSpace E L]
  [IsManifold 𝓘(ℝ, E) ∞ L] [DiffeologicalSpace L] [TauCeti.IsContMDiffCompatible E L]
  {H : Type uH} [Group H] [DiffeologicalSpace H] [Diffeology.IsDiffeologicalGroup H]
  {T : Type uT} [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
  (P : Diffeology.PrincipalBundle H L T) {d : ℕ}
  (ρ : H →* MvPowerSeries.CoordAuto (Fin d) ℝ) (hρ : Diffeology.DSmooth ρ)

/-- Underlying carrier type of `associatedFormalNeighborhood P ρ hρ` over `U`. -/
theorem associatedFormalNeighborhood_carrier (U : Opens L) :
    (associatedFormalNeighborhood P ρ hρ).carrier U = AssociatedFormalSection P ρ U := by rfl

/-- Canonical `ℝ`-algebra equivalence identifying `(associatedFormalNeighborhood P ρ hρ).Section U`
with `AssociatedFormalSection P ρ U`. -/
def associatedSectionEquiv (U : Opens L) :
    (associatedFormalNeighborhood P ρ hρ).Section U ≃ₐ[ℝ] AssociatedFormalSection P ρ U where
  toFun s := s.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Pointwise evaluation formula for `associatedSectionEquiv` on restricted sections. -/
@[simp] theorem associatedSectionEquiv_res_toFun {U V : Opens L} (hVU : V ≤ U)
    (f : (associatedFormalNeighborhood P ρ hρ).Section U)
    (p : {p : T // P.proj p ∈ (V : Set L)}) :
    (associatedSectionEquiv P ρ hρ V
      ((associatedFormalNeighborhood P ρ hρ).res hVU f)).toFun p =
      (associatedSectionEquiv P ρ hρ U f).toFun ⟨p.1, hVU p.2⟩ := by rfl

/-- Pointwise evaluation formula for `(associatedSectionEquiv P ρ hρ U).symm` under restriction. -/
theorem associatedSectionEquiv_symm_res_toFun {U V : Opens L} (hVU : V ≤ U)
    (f : AssociatedFormalSection P ρ U) (p : {p : T // P.proj p ∈ (V : Set L)}) :
    (associatedSectionEquiv P ρ hρ V ((associatedFormalNeighborhood P ρ hρ).res hVU
      ((associatedSectionEquiv P ρ hρ U).symm f))).toFun p = f.toFun ⟨p.1, hVU p.2⟩ := by rfl

/-- Augmentation formula on `associatedFormalNeighborhood` via `associatedSectionEquiv`. -/
@[simp] theorem associatedSectionEquiv_aug_apply {U : Opens L}
    (f : (associatedFormalNeighborhood P ρ hρ).Section U)
    (p : {p : T // P.proj p ∈ (U : Set L)}) :
    (associatedFormalNeighborhood P ρ hρ).aug U f ⟨P.proj p.1, p.2⟩ =
      MvPowerSeries.constantCoeff ((associatedSectionEquiv P ρ hρ U f).toFun p) := by
  change MvPowerSeries.constantCoeff ((associatedSectionEquiv P ρ hρ U f).toFun
    ⟨(P.surjective_proj (P.proj p.1)).choose,
      by rw [(P.surjective_proj (P.proj p.1)).choose_spec]; exact p.2⟩) =
    MvPowerSeries.constantCoeff ((associatedSectionEquiv P ρ hρ U f).toFun p)
  exact constantCoeff_eq_of_proj_eq (associatedSectionEquiv P ρ hρ U f) _ p
    (P.surjective_proj (P.proj p.1)).choose_spec

/-- Filtration characterization on `associatedFormalNeighborhood` via `associatedSectionEquiv`. -/
@[simp] theorem associatedFormalNeighborhood_mem_fil_iff {U : Opens L} {k : ℕ}
    {f : (associatedFormalNeighborhood P ρ hρ).Section U} :
    f ∈ (associatedFormalNeighborhood P ρ hρ).fil U k ↔
      ∀ p : {p : T // P.proj p ∈ (U : Set L)},
        (associatedSectionEquiv P ρ hρ U f).toFun p ∈ MvPowerSeries.varsIdeal (Fin d) ℝ ^ k := by
  rfl

/-- Direct filtration membership characterization for `associatedFormalNeighborhood`. -/
theorem associatedFormalNeighborhood_fil {U : Opens L} (k : ℕ) :
    (associatedFormalNeighborhood P ρ hρ).fil U k =
      Ideal.comap (associatedSectionEquiv P ρ hρ U).toRingHom
        { carrier := {f : AssociatedFormalSection P ρ U |
            ∀ p, f.toFun p ∈ MvPowerSeries.varsIdeal (Fin d) ℝ ^ k}
          zero_mem' := fun _ ↦ (MvPowerSeries.varsIdeal (Fin d) ℝ ^ k).zero_mem
          add_mem' := fun ha hb p ↦ (MvPowerSeries.varsIdeal (Fin d) ℝ ^ k).add_mem (ha p) (hb p)
          smul_mem' := fun c _ hf p ↦ by
            rw [smul_eq_mul, AssociatedFormalSection.mul_apply]
            exact Ideal.mul_mem_left _ (c.toFun p) (hf p) } := by
  ext f; rfl

end AssociatedFormalNeighborhoodAPI

end AssociatedFormalNeighborhood
end FormalFoliation
