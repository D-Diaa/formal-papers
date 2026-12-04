/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CompanionDet
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LimitPetri

/-!
# Nodal Slope-Jump Specialization and Gieseker–Petri on Twisted Elliptic Chains

This module completes the construction of `EllipticChainSpec` for the twisted `A_{e-1}`-smoothed
elliptic chain `TwistedChainSpec` by proving the nodal slope-jump identity
`EllipticChainSpec.order_sub_order`:

* `AlgebraicGeometry.TwistedChainSpec.order_sub_order`: for every nonzero `f : D.F` and every
  node `(i, hi : i + 1 < D.g)`,
  `((eval (i + 1) f).order - (eval i f).order : ℚ) = -e * p.ord (eval (i + 1) f).leadingCoeff +
    ∑_{D.spec Q = .node i hi} (Q.ord f * Q.degree) * D.nodePos i hi Q`.
* `AlgebraicGeometry.TwistedChainSpec.toEllipticChainSpec`: packages `TwistedChainSpec` into a
  complete `EllipticChainSpec`.
* `AlgebraicGeometry.TwistedChainSpec.petri_injective`: concludes Gieseker–Petri injectivity on
  `twistedChainField D.e D.u₀ D.g` whenever `D.p - D.q` is non-torsion on `E`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

namespace TwistedChainSpec

section SlopeSpec

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

omit [IsAlgClosed K] in
/-- Power of `PowerSeries.X` under `HahnSeries.ofPowerSeries`. -/
private theorem ofPowerSeries_X_pow (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ k) = HahnSeries.single (k : ℤ) (1 : K) := by
  rw [map_pow, HahnSeries.ofPowerSeries_X]
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]

omit [IsAlgClosed K] in
/-- Clear denominators of any finite family of Laurent series into `PowerSeries K`. -/
private theorem exists_clear_denom_laurent {ι : Type*} [Finite ι] (f : ι → LaurentSeries K) :
    ∃ (N : ℕ) (g : ι → PowerSeries K),
      ∀ i, HahnSeries.ofPowerSeries ℤ K (g i) = HahnSeries.single (N : ℤ) (1 : K) * f i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let N : ℕ := Finset.univ.sup fun i : ι ↦ (-(f i).order).toNat
  let g : ι → PowerSeries K := fun i ↦
    PowerSeries.mk fun k ↦ (HahnSeries.single (N : ℤ) (1 : K) * f i).coeff (k : ℤ)
  refine ⟨N, g, fun i ↦ ?_⟩
  ext k
  cases k with
  | ofNat j => simp [g]
  | negSucc j =>
    rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero j)]
    by_cases h0 : f i = 0
    · simp [h0]
    · symm
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) h0,
        HahnSeries.order_single one_ne_zero]
      have hle : (-(f i).order).toNat ≤ N :=
        Finset.le_sup (f := fun i : ι ↦ (-(f i).order).toNat) (Finset.mem_univ i)
      have hlt : Int.negSucc j < 0 := Int.negSucc_lt_zero j
      omega

/-- Formal divisibility at a node `(i, hi)` implies `Q.ord s ≤ Q.ord z` at every place `Q`
specializing to that node. -/
private theorem ord_ge_of_nodeLocHom_dvd (i : ℕ) (hi : i + 1 < D.g)
    {s z : D.finChart} (hs : s ≠ 0) {Q : Place (LaurentSeries K) D.F}
    (hQ : D.spec Q = .node i hi)
    (hdiv : ∃ q : nodeSubring K D.e, D.nodeLocHom i hi z = q * D.nodeLocHom i hi s)
    (hz : z.1 ≠ 0) :
    Q.ord s.1 ≤ Q.ord z.1 := by
  obtain ⟨q, hq⟩ := hdiv
  obtain ⟨b, c, hc_ev, hcz⟩ := D.node_krull_div i hi hq
  obtain ⟨hx, hres⟩ := D.placeSpecRes_fin_of_spec_node hQ
  have hres_c : placeSpecRes D.isFunctionField Q
      ⟨c.1, D.finChart_le_placeSpecSubring hx c.2⟩ ≠ 0 := by
    have h1 := hres (D.finPre c)
    have h2 : (⟨D.toF (D.finPre c), D.finChart_le_placeSpecSubring hx ⟨D.finPre c, rfl⟩⟩ :
        placeSpecSubring D.isFunctionField Q) = ⟨c.1, D.finChart_le_placeSpecSubring hx c.2⟩ :=
      Subtype.ext (D.toF_finPre c)
    rw [← h2, h1]; exact hc_ev
  have hc_ord0 : Q.ord c.1 = 0 :=
    place_ord_eq_zero_of_placeSpecRes_ne_zero D.isFunctionField Q hres_c
  have hc1 : c.1 ≠ 0 := fun h0 ↦ hres_c (by
    have : (⟨c.1, D.finChart_le_placeSpecSubring hx c.2⟩ :
        placeSpecSubring D.isFunctionField Q) = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hval : c.1 * z.1 = b.1 * s.1 := congrArg Subtype.val hcz
  have hs1 : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs
  have hb1 : b.1 ≠ 0 := fun h0 ↦ mul_ne_zero hc1 hz (by rw [hval, h0, zero_mul])
  have hb_nn : 0 ≤ Q.ord b.1 :=
    Q.mem_integers_iff_ord_nonneg.mp (D.finChart_le_placeSpecSubring hx b.2).1
  have hord := congrArg Q.ord hval
  rw [Q.ord_mul hc1 hz, Q.ord_mul hb1 hs1, hc_ord0, zero_add] at hord
  omega

/-- On any finite superset `S` of the support of `principal f`, the weighted sum over places
satisfying a predicate `P` equals the `sumWhere` over `S`. -/
private theorem sumWhere_rat_principal_eq_of_subset {f : D.F} (hf : f ≠ 0)
    (P : Place (LaurentSeries K) D.F → Prop)
    (w : Place (LaurentSeries K) D.F → ℚ)
    (S : Finset (Place (LaurentSeries K) D.F))
    (hsub : (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support ⊆ S) :
    sumWhere (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support P
      (fun Q ↦ ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * w Q) =
      sumWhere S P (fun Q ↦ ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * w Q) := by
  classical
  simp only [sumWhere_eq_sum_filter]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun Q hQ hnot ↦ ?_
  have hQnot : Q ∉ (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support :=
    fun h ↦ hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hQ).2⟩)
  have h0 : WeilDivisor.coeff (Divisor.principal D.isFunctionField (Units.mk0 f hf)) Q = 0 :=
    Finsupp.notMem_support_iff.mp hQnot
  rw [Divisor.coeff_principal D.isFunctionField (Units.mk0 f hf) Q, Units.val_mk0] at h0
  simp [h0]

/-- Step 1–2 of the nodal slope-jump proof: constructs the `M × M` power-series matrix `MuA_ps`
describing left multiplication by `uA = D.nodeCoordU i hi` on the `M`-element weighted basis
`nodeWeightedBasisElem K D.e Δ (-mR + r)` modulo `hTilde`, together with its determinant order
`Δ + D.e * mR`. -/
private theorem nodeAction_matrix_exists (i : ℕ) (hi : i + 1 < D.g)
    {Δ mL mR : ℤ} {hTilde : PowerSeries (LaurentSeries K)}
    (hhTilde_mem : nodeWeightedMem D.e Δ hTilde)
    (hstrict' : 0 < mL + mR ∧ -(D.e : ℤ) * mR < Δ ∧ Δ < (D.e : ℤ) * mL)
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff D.e Δ hTilde s = 0)
    (hLne : nodeLeadCoeff D.e Δ hTilde mL ≠ 0)
    (hRne : nodeLeadCoeff D.e Δ hTilde (-mR) ≠ 0) :
    let M : ℕ := (mL + mR).toNat
    let toL : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
    ∃ (MuA_ps : Matrix (Fin M) (Fin M) (PowerSeries K))
      (qMuA : Fin M → PowerSeries (LaurentSeries K)),
      (∀ r : Fin M, nodeWeightedMem D.e 0 (qMuA r)) ∧
      (∀ r : Fin M,
        nodeToLeft K D.he (D.nodeLocHom i hi (D.nodeCoordU i hi)) *
          nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
          (∑ s : Fin M, PowerSeries.map HahnSeries.C (MuA_ps r s) *
            nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qMuA r * hTilde) ∧
      (MuA_ps.map toL).det ≠ 0 ∧
      (MuA_ps.map toL).det.order = Δ + (D.e : ℤ) * mR := by
  intro M toL
  have hMpos : 0 < M := by dsimp only [M]; omega
  have hMZ : (M : ℤ) = mL + mR := Int.toNat_of_nonneg (by omega)
  let uA : D.finChart := D.nodeCoordU i hi
  obtain ⟨_, _, α, _, hα_unit, _, _, _, huA_loc, _, _, _⟩ :=
    Classical.choose_spec (D.exists_node_coords i hi)
  have huA_loc' : D.nodeLocHom i hi uA = nodeGenU K D.he * α := huA_loc
  let w : Fin M → ℕ := fun r ↦ nodeWeight D.e Δ (-mR + (r.1 : ℤ))
  have hw0 : (w ⟨0, hMpos⟩ : ℤ) = Δ + (D.e : ℤ) * mR := by
    have hneg : Δ - (D.e : ℤ) * (-mR + ((0 : ℕ) : ℤ)) = Δ + (D.e : ℤ) * mR := by ring
    have hge : 0 ≤ Δ + (D.e : ℤ) * mR := by linarith [hstrict'.2.1]
    change (((max 0 (Δ - (D.e : ℤ) * (-mR + ((0 : ℕ) : ℤ)))).toNat : ℕ) : ℤ) =
      Δ + (D.e : ℤ) * mR
    rw [hneg, max_eq_right hge, Int.toNat_of_nonneg hge]
  have hw_anti : ∀ (r : Fin M) (hr : r.1 + 1 < M), w ⟨r.1 + 1, hr⟩ ≤ w r := by
    intro r hr
    change (max 0 (Δ - (D.e : ℤ) * (-mR + ((r.1 + 1 : ℕ) : ℤ)))).toNat ≤
      (max 0 (Δ - (D.e : ℤ) * (-mR + (r.1 : ℤ)))).toNat
    have he_pos : (1 : ℤ) ≤ (D.e : ℤ) := by exact_mod_cast D.he
    have hdiff : Δ - (D.e : ℤ) * (-mR + ((r.1 + 1 : ℕ) : ℤ)) ≤
        Δ - (D.e : ℤ) * (-mR + (r.1 : ℤ)) := by
      have : ((r.1 + 1 : ℕ) : ℤ) = (r.1 : ℤ) + 1 := Nat.cast_succ r.1
      rw [this]; nlinarith
    exact Int.toNat_le_toNat (max_le_max_left 0 hdiff)
  let uML : PowerSeries (LaurentSeries K) := PowerSeries.C (HahnSeries.single mL (1 : K))
  have huML_mem : nodeWeightedMem D.e Δ uML := by
    intro j n hne
    rw [PowerSeries.coeff_C] at hne
    split_ifs at hne with hj
    · subst hj
      rw [HahnSeries.coeff_single] at hne
      split_ifs at hne with hn
      · subst hn; omega
      · exact absurd rfl hne
    · simp at hne
  obtain ⟨γ, qUraw, hqUraw_mem, huML_div, hγ0_eq⟩ :=
    nodeWeighted_div_span D.he hhTilde_mem (Or.inr hstrict') hmid hLne hRne uML huML_mem
  have hγ0_ne : PowerSeries.constantCoeff (γ ⟨0, hMpos⟩) ≠ 0 := by
    rw [hγ0_eq hMpos]
    have hlead_mL : nodeLeadCoeff D.e Δ uML mL = 1 := by
      change (PowerSeries.coeff (nodeWeight D.e Δ mL) uML).coeff mL = 1
      have hw_mL : nodeWeight D.e Δ mL = 0 :=
        Int.toNat_eq_zero.mpr (max_le (le_refl 0) (by linarith [hstrict'.2.2]))
      rw [hw_mL, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
        HahnSeries.coeff_single_same]
    have hlead_mR : nodeLeadCoeff D.e Δ uML (-mR) = 0 := by
      change (PowerSeries.coeff (nodeWeight D.e Δ (-mR)) uML).coeff (-mR) = 0
      have hw_mR : nodeWeight D.e Δ (-mR) ≠ 0 := by
        change (max 0 (Δ - (D.e : ℤ) * (-mR))).toNat ≠ 0
        have hpos : 0 < Δ - (D.e : ℤ) * (-mR) := by linarith [hstrict'.2.1]
        rw [max_eq_right (le_of_lt hpos)]
        omega
      rw [PowerSeries.coeff_C]
      simp [hw_mR]
    rw [hlead_mR, hlead_mL, zero_sub, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero one_ne_zero hLne) hRne
  let MU_ps : Matrix (Fin M) (Fin M) (PowerSeries K) := fun r s ↦
    if hr : r.1 + 1 < M then
      if s.1 = r.1 + 1 then PowerSeries.X ^ (w r - w ⟨r.1 + 1, hr⟩) else 0
    else PowerSeries.X ^ (w r) * γ s
  let qU_vec : Fin M → PowerSeries (LaurentSeries K) := fun r ↦
    if r.1 + 1 < M then 0 else PowerSeries.X ^ (w r) * qUraw
  have hqU_mem : ∀ r : Fin M, nodeWeightedMem D.e 0 (qU_vec r) := fun r ↦ by
    dsimp only [qU_vec]
    split_ifs
    · exact nodeWeightedMem_zero K D.e 0
    · intro j n hne
      rw [PowerSeries.coeff_X_pow_mul'] at hne
      split_ifs at hne with hle
      · have := hqUraw_mem (j - w r) n hne; omega
      · simp at hne
  have hMU_eq : ∀ r : Fin M,
      nodeToLeft K D.he (nodeGenU K D.he) * nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
        (∑ s : Fin M, PowerSeries.map HahnSeries.C (MU_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qU_vec r * hTilde := by
    intro r
    rw [nodeToLeft_nodeGenU D.he]
    by_cases hr : r.1 + 1 < M
    · simp only [qU_vec, hr, ↓reduceIte, zero_mul, add_zero]
      have hsum : ∑ s : Fin M, PowerSeries.map HahnSeries.C (MU_ps r s) *
            nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ)) =
          PowerSeries.X ^ (w r - w ⟨r.1 + 1, hr⟩) *
            nodeWeightedBasisElem K D.e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ)) := by
        refine (Finset.sum_eq_single ⟨r.1 + 1, hr⟩ (fun s _ hne ↦ ?_) (by simp)).trans ?_
        · have hs : s.1 ≠ r.1 + 1 := fun h0 ↦ hne (Fin.ext h0)
          simp only [MU_ps, hr, ↓reduceDIte, hs, ↓reduceIte, map_zero, zero_mul]
        · simp only [MU_ps, hr, ↓reduceDIte, ↓reduceIte, map_pow, PowerSeries.map_X]
      rw [hsum]
      change PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
          (PowerSeries.X ^ nodeWeight D.e Δ (-mR + (r.1 : ℤ)) *
            PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K))) =
        PowerSeries.X ^ (w r - w ⟨r.1 + 1, hr⟩) *
          (PowerSeries.X ^ nodeWeight D.e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ)) *
            PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K)))
      dsimp only [w]
      have hsub : (nodeWeight D.e Δ (-mR + (r.1 : ℤ)) -
            nodeWeight D.e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ))) +
          nodeWeight D.e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ)) =
          nodeWeight D.e Δ (-mR + (r.1 : ℤ)) :=
        Nat.sub_add_cancel (hw_anti r hr)
      have hsing : PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
          PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K)) =
          PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K)) := by
        rw [← map_mul, HahnSeries.single_mul_single, one_mul]
        have : (1 : ℤ) + (-mR + (r.1 : ℤ)) = -mR + ((r.1 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]
      calc PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
            (PowerSeries.X ^ nodeWeight D.e Δ (-mR + (r.1 : ℤ)) *
              PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K)))
          = PowerSeries.X ^ nodeWeight D.e Δ (-mR + (r.1 : ℤ)) *
              (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
                PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K))) :=
              mul_left_comm _ _ _
        _ = PowerSeries.X ^ nodeWeight D.e Δ (-mR + (r.1 : ℤ)) *
              PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K)) := by
              rw [hsing]
        _ = PowerSeries.X ^ (nodeWeight D.e Δ (-mR + (r.1 : ℤ)) -
                nodeWeight D.e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ))) *
              (PowerSeries.X ^ nodeWeight D.e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ)) *
                PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K))) := by
              rw [← mul_assoc, ← pow_add, hsub]
    · simp only [qU_vec, hr, ↓reduceIte]
      have hlast : PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
          nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
          PowerSeries.X ^ w r * uML := by
        change PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
            (PowerSeries.X ^ nodeWeight D.e Δ (-mR + (r.1 : ℤ)) *
              PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K))) =
          PowerSeries.X ^ w r * uML
        dsimp only [uML, w]
        have hsing : PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
            PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K)) =
            PowerSeries.C (HahnSeries.single mL (1 : K)) := by
          rw [← map_mul, HahnSeries.single_mul_single, one_mul]
          have : (1 : ℤ) + (-mR + (r.1 : ℤ)) = mL := by omega
          rw [this]
        calc _ = PowerSeries.X ^ nodeWeight D.e Δ (-mR + (r.1 : ℤ)) *
              (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
                PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K))) :=
              mul_left_comm _ _ _
          _ = _ := by rw [hsing]
      rw [hlast, huML_div, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [MU_ps, hr, ↓reduceDIte, map_mul, map_pow, PowerSeries.map_X, mul_assoc]
      · ring
  obtain ⟨Mα_ps, qα_vec, hMα_unit, hqα_mem, hMα_eq⟩ :=
    nodeWeighted_unit_matrix D.he hhTilde_mem hstrict' hmid hLne hRne hα_unit
  let MuA_ps : Matrix (Fin M) (Fin M) (PowerSeries K) := Mα_ps * MU_ps
  have hMuA_eq : ∀ r : Fin M, ∃ q : PowerSeries (LaurentSeries K),
      nodeWeightedMem D.e 0 q ∧
      nodeToLeft K D.he (D.nodeLocHom i hi uA) *
          nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
        (∑ s : Fin M, PowerSeries.map HahnSeries.C (MuA_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + q * hTilde := by
    intro r
    have hmap_mem : ∀ p : PowerSeries K,
        nodeWeightedMem D.e 0 (PowerSeries.map HahnSeries.C p) := fun p j k hne ↦ by
      rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single] at hne
      split_ifs at hne with hk
      · subst hk; simp
      · exact absurd rfl hne
    have hq_mem : nodeWeightedMem D.e 0
        (nodeToLeft K D.he (nodeGenU K D.he) * qα_vec r +
          ∑ k : Fin M, PowerSeries.map HahnSeries.C (Mα_ps r k) * qU_vec k) := by
      have hsum_mem : ∀ s : Finset (Fin M), nodeWeightedMem D.e 0
          (∑ k ∈ s, PowerSeries.map HahnSeries.C (Mα_ps r k) * qU_vec k) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using nodeWeightedMem_zero K D.e 0
        | cons b s hb ih =>
          rw [Finset.sum_cons]
          exact nodeWeightedMem_add (nodeWeightedMem_mul_left (hmap_mem _) (hqU_mem b)) ih
      exact nodeWeightedMem_add
        (nodeWeightedMem_mul_left (nodeToLeft_mem_weighted_zero D.he _) (hqα_mem r))
        (hsum_mem Finset.univ)
    refine ⟨_, hq_mem, ?_⟩
    rw [huA_loc', map_mul, mul_assoc, hMα_eq r, mul_add, Finset.mul_sum]
    have hterm : ∀ k : Fin M,
        nodeToLeft K D.he (nodeGenU K D.he) * (PowerSeries.map HahnSeries.C (Mα_ps r k) *
          nodeWeightedBasisElem K D.e Δ (-mR + (k.1 : ℤ))) =
        (∑ s : Fin M, PowerSeries.map HahnSeries.C (Mα_ps r k * MU_ps k s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) +
        (PowerSeries.map HahnSeries.C (Mα_ps r k) * qU_vec k) * hTilde := fun k ↦ by
      rw [mul_left_comm, hMU_eq k, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun s _ ↦ by rw [map_mul, mul_assoc])
        (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_comm]
    have hsum_mat : ∑ s : Fin M, ∑ k : Fin M,
          PowerSeries.map HahnSeries.C (Mα_ps r k * MU_ps k s) *
            nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ)) =
        ∑ s : Fin M, PowerSeries.map HahnSeries.C (MuA_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]; rfl
    rw [hsum_mat, ← Finset.sum_mul, add_assoc]
    exact congrArg₂ (· + ·) rfl (by rw [add_mul, mul_assoc, add_comm])
  choose qMuA hqMuA_mem hMuA_spec using hMuA_eq
  let Mα_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := Mα_ps.map toL
  let MU_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := MU_ps.map toL
  have hMα_det_ord : (Mα_L.det).order = 0 ∧ Mα_L.det ≠ 0 := by
    have hmap : Mα_L.det = toL Mα_ps.det := (RingHom.map_det toL Mα_ps).symm
    rw [hmap]
    have hc0 : PowerSeries.constantCoeff Mα_ps.det ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mp hMα_unit).ne_zero
    have hcoeff0 : (toL Mα_ps.det).coeff 0 = PowerSeries.constantCoeff Mα_ps.det := by
      have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) Mα_ps.det 0
      simpa [toL, PowerSeries.coeff_zero_eq_constantCoeff] using h0
    have hne : toL Mα_ps.det ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun x : LaurentSeries K ↦ x.coeff 0) h0
      rw [hcoeff0, HahnSeries.coeff_zero] at h1
      exact hc0 h1
    refine ⟨le_antisymm ?_ (order_ofPowerSeries_nonneg _), hne⟩
    refine HahnSeries.order_le_of_coeff_ne_zero ?_
    rw [hcoeff0]; exact hc0
  have hMU_L_eq : MU_L = fun r s ↦
      if hr : r.1 + 1 < M then
        if s.1 = r.1 + 1 then
          HahnSeries.single ((w r - w ⟨r.1 + 1, hr⟩ : ℕ) : ℤ) (1 : K)
        else 0
      else
        HahnSeries.single (w r : ℤ) (1 : K) * HahnSeries.ofPowerSeries ℤ K (γ s) := by
    refine Matrix.ext fun r s ↦ ?_
    change toL (MU_ps r s) = _
    dsimp only [MU_ps]
    by_cases hr : r.1 + 1 < M
    · simp only [hr, ↓reduceDIte]
      by_cases hs : s.1 = r.1 + 1
      · simp only [hs, ↓reduceIte]; exact ofPowerSeries_X_pow (K := K) _
      · simp only [hs, ↓reduceIte]; exact map_zero toL
    · simp only [hr, ↓reduceDIte, map_mul]
      rw [show toL (PowerSeries.X ^ w r) = HahnSeries.single (w r : ℤ) (1 : K) from
        ofPowerSeries_X_pow (K := K) (w r)]
  obtain ⟨hMU_ne, hMU_ord⟩ := companion_matrix_det_order hMpos w hw_anti γ hγ0_ne
  rw [← hMU_L_eq] at hMU_ne hMU_ord
  have hdet_mul : (MuA_ps.map toL).det = Mα_L.det * MU_L.det := by
    dsimp only [MuA_ps, Mα_L, MU_L]
    rw [Matrix.map_mul, Matrix.det_mul]
  refine ⟨MuA_ps, qMuA, hqMuA_mem, hMuA_spec, ?_, ?_⟩
  · rw [hdet_mul]; exact mul_ne_zero hMα_det_ord.2 hMU_ne
  · rw [hdet_mul, HahnSeries.order_mul hMα_det_ord.2 hMU_ne, hMα_det_ord.1, zero_add, hMU_ord, hw0]

/-- Step 3–5 of the nodal slope-jump proof: expands a basis `y : Fin M → D.finChart` (linearly
independent modulo `n` on `S`) in the weighted basis modulo `hTilde` with matrix `P_ps`, and proves
that `(P_ps.map toL).det ≠ 0`. -/
private theorem nodeAction_basis_expansion {a : D.finChart} (ha : a ≠ 0) (i : ℕ) (hi : i + 1 < D.g)
    {vL vR : ℕ} {Δ mL mR : ℤ} {hTilde : PowerSeries (LaurentSeries K)}
    (hΔ_eq : Δ = (vR : ℤ) - (vL : ℤ))
    (hh_eq : nodeToLeft K D.he (D.nodeLocHom i hi a) = PowerSeries.X ^ vL * hTilde)
    (hhTilde_mem : nodeWeightedMem D.e Δ hTilde)
    (hstrict' : 0 < mL + mR ∧ -(D.e : ℤ) * mR < Δ ∧ Δ < (D.e : ℤ) * mL)
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff D.e Δ hTilde s = 0)
    (hLne : nodeLeadCoeff D.e Δ hTilde mL ≠ 0)
    (hRne : nodeLeadCoeff D.e Δ hTilde (-mR) ≠ 0)
    (S : Finset (Place (LaurentSeries K) D.F))
    (hS_sub : ∀ Q ∈ S, D.spec Q = .node i hi)
    (hS_xF : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q)
    (n : Place (LaurentSeries K) D.F → ℕ)
    (hn_eq : ∀ Q ∈ S, (n Q : ℤ) = Q.ord a.1)
    (hM_nat_eq : (mL + mR).toNat = ∑ Q ∈ S, n Q * Q.degree) :
    let M : ℕ := (mL + mR).toNat
    let toL : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
    ∃ (y : Fin M → D.finChart)
      (P_ps : Matrix (Fin M) (Fin M) (PowerSeries K))
      (qP : Fin M → PowerSeries (LaurentSeries K)),
      (∀ c : Fin M → PowerSeries K, (∃ r, c r ≠ 0) →
        let z : D.F := ∑ r : Fin M,
          algebraMap (LaurentSeries K) D.F (toL (c r)) * (y r).1
        z ≠ 0 ∧ ∃ Q ∈ S, Q.ord z < (n Q : ℤ)) ∧
      (∀ r : Fin M, nodeWeightedMem D.e 0 (qP r)) ∧
      (∀ r : Fin M,
        PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y r)) =
          (∑ s : Fin M, PowerSeries.map HahnSeries.C (P_ps r s) *
            nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qP r * hTilde) ∧
      (P_ps.map toL).det ≠ 0 := by
  intro M toL
  let tA : D.finChart :=
    ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
      ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  have htA_loc : D.nodeLocHom i hi tA = nodeScalar K D.e PowerSeries.X :=
    D.nodeLocHom_powerSeries i hi PowerSeries.X
  have htA_val : tA.1 = algebraMap (LaurentSeries K) D.F (HahnSeries.single (1 : ℤ) (1 : K)) := by
    change D.toF (algebraMap (PowerSeries K) _ PowerSeries.X) = _
    rw [twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ PowerSeries.X,
      HahnSeries.ofPowerSeries_X]
  have htA_ne : tA.1 ≠ 0 := by
    rw [htA_val]
    exact (map_ne_zero (algebraMap (LaurentSeries K) D.F)).mpr
      (HahnSeries.single_ne_zero one_ne_zero)
  have hkrull_vanish : ∀ (z : D.finChart) (qRaw : PowerSeries (LaurentSeries K)),
      nodeWeightedMem D.e 0 qRaw →
      PowerSeries.X ^ vL * nodeToLeft K D.he (D.nodeLocHom i hi z) =
        qRaw * (PowerSeries.X ^ vL * hTilde) →
      ∀ Q ∈ S, z.1 = 0 ∨ (n Q : ℤ) ≤ Q.ord z.1 := by
    intro z qRaw hqRaw hL_eq Q hQS
    by_cases hz0 : z.1 = 0
    · exact Or.inl hz0
    · right
      have hX : nodeToLeft K D.he (nodeScalar K D.e PowerSeries.X) = PowerSeries.X := by
        refine (twistedNodeToLeft_nodeScalar D.he D.u₀ PowerSeries.X).trans ?_
        rw [PowerSeries.map_X]
      have hdiv : ∃ q : nodeSubring K D.e,
          D.nodeLocHom i hi (tA ^ vL * z) = q * D.nodeLocHom i hi a := by
        obtain ⟨q, hqL⟩ := exists_nodeSubring_of_weighted_zero D.he hqRaw
        refine ⟨q, injective_nodeToLeft K D.he ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, htA_loc, hX, hL_eq, hqL, hh_eq]
      have hprod_ne : (tA ^ vL * z).1 ≠ 0 := by
        change tA.1 ^ vL * z.1 ≠ 0
        exact mul_ne_zero (pow_ne_zero vL htA_ne) hz0
      have hQord := D.ord_ge_of_nodeLocHom_dvd i hi ha (hS_sub Q hQS) hdiv hprod_ne
      change Q.ord a.1 ≤ Q.ord (tA.1 ^ vL * z.1) at hQord
      rw [Q.ord_mul (pow_ne_zero vL htA_ne) hz0, Q.ord_pow,
        show Q.ord tA.1 = 0 by rw [htA_val]; exact Q.ord_algebraMap _, mul_zero, zero_add] at hQord
      rw [hn_eq Q hQS]; exact hQord
  obtain ⟨y0, hy0⟩ := D.exists_finChart_linIndep_mod S hS_xF n
  let eFin : Fin M ≃ Fin (∑ Q ∈ S, n Q * Q.degree) := finCongr hM_nat_eq
  let y : Fin M → D.finChart := fun r ↦ y0 (eFin r)
  have hy : ∀ c : Fin M → PowerSeries K, (∃ r, c r ≠ 0) →
      let z : D.F := ∑ r : Fin M,
        algebraMap (LaurentSeries K) D.F (toL (c r)) * (y r).1
      z ≠ 0 ∧ ∃ Q ∈ S, Q.ord z < (n Q : ℤ) := by
    intro c hc
    let c0 : Fin (∑ Q ∈ S, n Q * Q.degree) → PowerSeries K := fun r ↦ c (eFin.symm r)
    have hc0 : ∃ r, c0 r ≠ 0 := by
      obtain ⟨r, hr⟩ := hc; exact ⟨eFin r, by simpa [c0] using hr⟩
    have hsum_eq : (∑ r : Fin M,
          algebraMap (LaurentSeries K) D.F (toL (c r)) * (y r).1) =
        ∑ r : Fin (∑ Q ∈ S, n Q * Q.degree),
          algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c0 r)) * (y0 r).1 :=
      Fintype.sum_equiv eFin _ _ fun r ↦ by simp [c0, y, toL]
    simpa only [hsum_eq] using hy0 c0 hc0
  have hP_ex : ∀ r : Fin M, ∃ (c : Fin M → PowerSeries K) (q : PowerSeries (LaurentSeries K)),
      nodeWeightedMem D.e 0 q ∧
      PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y r)) =
        (∑ s : Fin M, PowerSeries.map HahnSeries.C (c s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + q * hTilde := fun r ↦ by
    have hshift : nodeWeightedMem D.e Δ
        (PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y r))) := by
      intro j k hne
      rw [PowerSeries.coeff_X_pow_mul'] at hne
      split_ifs at hne with hle
      · have h0 := nodeToLeft_mem_weighted_zero D.he (D.nodeLocHom i hi (y r)) (j - vR) k hne
        omega
      · simp at hne
    obtain ⟨c, q, hq, heq, _⟩ :=
      nodeWeighted_div_span D.he hhTilde_mem (Or.inr hstrict') hmid hLne hRne _ hshift
    exact ⟨c, q, hq, heq⟩
  choose P_fn qP hqP_mem hP_eq using hP_ex
  let P_ps : Matrix (Fin M) (Fin M) (PowerSeries K) := Matrix.of P_fn
  let P_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := P_ps.map toL
  have hP_det_ne : P_L.det ≠ 0 := by
    intro hdet0
    have hdetT0 : P_L.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
    obtain ⟨Nv, c, hc_eq⟩ := exists_clear_denom_laurent v
    have hc_ne : ∃ r : Fin M, c r ≠ 0 := by
      have hex : ∃ r : Fin M, v r ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨r, hr⟩ := hex
      refine ⟨r, fun h0 ↦ ?_⟩
      have := hc_eq r; rw [h0, map_zero] at this
      exact mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) hr this.symm
    have hcP0 : ∀ s : Fin M, ∑ r : Fin M, c r * P_ps r s = 0 := fun s ↦ by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      change toL (∑ r : Fin M, c r * P_ps r s) = toL 0
      rw [map_sum, map_zero]
      have h1 : ∑ r : Fin M, toL (c r * P_ps r s) =
          HahnSeries.single (Nv : ℤ) (1 : K) * (P_L.transpose.mulVec v) s := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P_L, Matrix.map_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, hc_eq r]; ring
      rw [h1, congrFun hv_mul s, Pi.zero_apply, mul_zero]
    let cA : Fin M → D.finChart := fun r ↦
      ⟨D.toF (algebraMap (PowerSeries K) _ (c r)), ⟨algebraMap (PowerSeries K) _ (c r), rfl⟩⟩
    let zA : D.finChart := ∑ r : Fin M, cA r * y r
    have hX : nodeToLeft K D.he (nodeScalar K D.e PowerSeries.X) = PowerSeries.X := by
      refine (twistedNodeToLeft_nodeScalar D.he D.u₀ PowerSeries.X).trans ?_
      rw [PowerSeries.map_X]
    have hcL : ∀ r : Fin M,
        nodeToLeft K D.he (D.nodeLocHom i hi (cA r)) = PowerSeries.map HahnSeries.C (c r) :=
      fun r ↦ by
        rw [D.nodeLocHom_powerSeries i hi (c r)]
        refine (twistedNodeToLeft_nodeScalar D.he D.u₀ (c r)).trans ?_
        ext j k
        simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    have hqRaw_mem : nodeWeightedMem D.e 0
        (∑ r : Fin M, PowerSeries.map HahnSeries.C (c r) * qP r) := by
      have hmap_mem : ∀ p : PowerSeries K,
          nodeWeightedMem D.e 0 (PowerSeries.map HahnSeries.C p) := fun p j k hne ↦ by
        rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single] at hne
        split_ifs at hne with hk
        · subst hk; simp
        · exact absurd rfl hne
      have hsum_mem : ∀ ss : Finset (Fin M), nodeWeightedMem D.e 0
          (∑ r ∈ ss, PowerSeries.map HahnSeries.C (c r) * qP r) := by
        intro ss
        induction ss using Finset.cons_induction with
        | empty => simpa using nodeWeightedMem_zero K D.e 0
        | cons b ss hb ih =>
          rw [Finset.sum_cons]
          exact nodeWeightedMem_add (nodeWeightedMem_mul_left (hmap_mem _) (hqP_mem b)) ih
      exact hsum_mem Finset.univ
    have hL_eq : PowerSeries.X ^ vL * nodeToLeft K D.he (D.nodeLocHom i hi (tA ^ vR * zA)) =
        (∑ r : Fin M, PowerSeries.map HahnSeries.C (c r) * qP r) *
          (PowerSeries.X ^ vL * hTilde) := by
      have hmid_eq : PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi zA) =
          (∑ r : Fin M, PowerSeries.map HahnSeries.C (c r) * qP r) * hTilde := by
        simp only [zA, map_sum, map_mul, Finset.mul_sum]
        have h1 : ∀ r : Fin M,
            PowerSeries.X ^ vR * (nodeToLeft K D.he (D.nodeLocHom i hi (cA r)) *
              nodeToLeft K D.he (D.nodeLocHom i hi (y r))) =
            (∑ s : Fin M, PowerSeries.map HahnSeries.C (c r * P_ps r s) *
              nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) +
            (PowerSeries.map HahnSeries.C (c r) * qP r) * hTilde := fun r ↦ by
          rw [hcL r, mul_left_comm, hP_eq r, mul_add, Finset.mul_sum]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun s _ ↦ by
              rw [map_mul, mul_assoc]; rfl)
            (mul_assoc _ _ _).symm
        rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_add_distrib, Finset.sum_comm]
        have hzero : ∑ s : Fin M, ∑ r : Fin M,
            PowerSeries.map HahnSeries.C (c r * P_ps r s) *
              nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [← Finset.sum_mul, ← map_sum, hcP0 s, map_zero, zero_mul]
        rw [hzero, zero_add, ← Finset.sum_mul]
      have h1 : PowerSeries.X ^ vL * (PowerSeries.X ^ vR *
            nodeToLeft K D.he (D.nodeLocHom i hi zA)) =
          (∑ r : Fin M, PowerSeries.map HahnSeries.C (c r) * qP r) *
            (PowerSeries.X ^ vL * hTilde) := by
        rw [hmid_eq, mul_left_comm]
      rw [map_mul, map_mul, map_pow, map_pow, htA_loc, hX]
      exact h1
    have hvan := hkrull_vanish (tA ^ vR * zA) _ hqRaw_mem hL_eq
    obtain ⟨hz_ne, Q, hQS, hQ_lt⟩ := hy c hc_ne
    have hzA_val : zA.1 = ∑ r : Fin M,
        algebraMap (LaurentSeries K) D.F (toL (c r)) * (y r).1 := by
      simp [zA, cA, toL, twistedChainRingToField_algebraMap]
    have hprod_ne : (tA ^ vR * zA).1 ≠ 0 := by
      change tA.1 ^ vR * zA.1 ≠ 0
      exact mul_ne_zero (pow_ne_zero vR htA_ne) (hzA_val ▸ hz_ne)
    have hge := (hvan Q hQS).resolve_left hprod_ne
    change (n Q : ℤ) ≤ Q.ord (tA.1 ^ vR * zA.1) at hge
    rw [Q.ord_mul (pow_ne_zero vR htA_ne) (hzA_val ▸ hz_ne), Q.ord_pow,
      show Q.ord tA.1 = 0 by rw [htA_val]; exact Q.ord_algebraMap _, mul_zero, zero_add,
      hzA_val] at hge
    omega
  exact ⟨y, P_ps, qP, hy, hqP_mem, hP_eq, hP_det_ne⟩

/-- Helper proving that `tA^(NR+vR) * (uA * y r) - ∑ R_A t * (tA^vR * y t)` maps into
`nodeWeightedMem 0 * hTilde` under `nodeToLeft ∘ nodeLocHom`. -/
private theorem nodeAction_diff_div (i : ℕ) (hi : i + 1 < D.g)
    {vR NR : ℕ} {Δ mL mR : ℤ} {hTilde : PowerSeries (LaurentSeries K)}
    (MuA_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (qMuA : Fin (mL + mR).toNat → PowerSeries (LaurentSeries K))
    (hqMuA_mem : ∀ r, nodeWeightedMem D.e 0 (qMuA r))
    (hMuA_spec : ∀ r,
      nodeToLeft K D.he (D.nodeLocHom i hi (D.nodeCoordU i hi)) *
        nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
        (∑ s, PowerSeries.map HahnSeries.C (MuA_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qMuA r * hTilde)
    (y : Fin (mL + mR).toNat → D.finChart)
    (P_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (qP : Fin (mL + mR).toNat → PowerSeries (LaurentSeries K))
    (hqP_mem : ∀ r, nodeWeightedMem D.e 0 (qP r))
    (hP_eq : ∀ r,
      PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y r)) =
        (∑ s, PowerSeries.map HahnSeries.C (P_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qP r * hTilde)
    (R_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (hR_ps_mul : R_ps * P_ps = ((PowerSeries.X : PowerSeries K) ^ NR) • (P_ps * MuA_ps))
    (r : Fin (mL + mR).toNat) :
    let tA : D.finChart :=
      ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
        ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
    let R_A : Fin (mL + mR).toNat → D.finChart := fun t ↦
      ⟨D.toF (algebraMap (PowerSeries K) _ (R_ps r t)),
        ⟨algebraMap (PowerSeries K) _ (R_ps r t), rfl⟩⟩
    ∃ qRaw : PowerSeries (LaurentSeries K), nodeWeightedMem D.e 0 qRaw ∧
      nodeToLeft K D.he (D.nodeLocHom i hi
        (tA ^ (NR + vR) * (D.nodeCoordU i hi * y r) -
          ∑ t, R_A t * (tA ^ vR * y t))) = qRaw * hTilde := by
  classical
  intro tA R_A
  let uA : D.finChart := D.nodeCoordU i hi
  let M : ℕ := (mL + mR).toNat
  have htA_loc : D.nodeLocHom i hi tA = nodeScalar K D.e PowerSeries.X :=
    D.nodeLocHom_powerSeries i hi PowerSeries.X
  have hX : nodeToLeft K D.he (nodeScalar K D.e PowerSeries.X) = PowerSeries.X := by
    refine (twistedNodeToLeft_nodeScalar D.he D.u₀ PowerSeries.X).trans ?_
    rw [PowerSeries.map_X]
  have hRA_L : ∀ t : Fin M,
      nodeToLeft K D.he (D.nodeLocHom i hi (R_A t)) = PowerSeries.map HahnSeries.C (R_ps r t) :=
    fun t ↦ by
      rw [D.nodeLocHom_powerSeries i hi (R_ps r t)]
      refine (twistedNodeToLeft_nodeScalar D.he D.u₀ (R_ps r t)).trans ?_
      ext j k
      simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
  have hmap_mem : ∀ p : PowerSeries K,
      nodeWeightedMem D.e 0 (PowerSeries.map HahnSeries.C p) := fun p j k hne ↦ by
    rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single] at hne
    split_ifs at hne with hk
    · subst hk; simp
    · exact absurd rfl hne
  let qRaw : PowerSeries (LaurentSeries K) :=
    PowerSeries.X ^ NR * (nodeToLeft K D.he (D.nodeLocHom i hi uA) * qP r +
      ∑ s : Fin M, PowerSeries.map HahnSeries.C (P_ps r s) * qMuA s) -
    ∑ t : Fin M, PowerSeries.map HahnSeries.C (R_ps r t) * qP t
  have hqRaw_mem : nodeWeightedMem D.e 0 qRaw := by
    have hsum1 : ∀ ss : Finset (Fin M), nodeWeightedMem D.e 0
        (∑ s ∈ ss, PowerSeries.map HahnSeries.C (P_ps r s) * qMuA s) := by
      intro ss
      induction ss using Finset.cons_induction with
      | empty => simpa using nodeWeightedMem_zero K D.e 0
      | cons b ss hb ih =>
        rw [Finset.sum_cons]
        exact nodeWeightedMem_add (nodeWeightedMem_mul_left (hmap_mem _) (hqMuA_mem b)) ih
    have hsum2 : ∀ ss : Finset (Fin M), nodeWeightedMem D.e 0
        (∑ t ∈ ss, PowerSeries.map HahnSeries.C (R_ps r t) * qP t) := by
      intro ss
      induction ss using Finset.cons_induction with
      | empty => simpa using nodeWeightedMem_zero K D.e 0
      | cons b ss hb ih =>
        rw [Finset.sum_cons]
        exact nodeWeightedMem_add (nodeWeightedMem_mul_left (hmap_mem _) (hqP_mem b)) ih
    have hXNR_mem : nodeWeightedMem D.e 0
        (PowerSeries.X ^ NR * (nodeToLeft K D.he (D.nodeLocHom i hi uA) * qP r +
          ∑ s : Fin M, PowerSeries.map HahnSeries.C (P_ps r s) * qMuA s)) := by
      have hinner := nodeWeightedMem_add
        (nodeWeightedMem_mul_left (nodeToLeft_mem_weighted_zero D.he (D.nodeLocHom i hi uA))
          (hqP_mem r))
        (hsum1 Finset.univ)
      intro j k hne
      rw [PowerSeries.coeff_X_pow_mul'] at hne
      split_ifs at hne with hle
      · have := hinner (j - NR) k hne; omega
      · simp at hne
    exact nodeWeightedMem_sub hXNR_mem (hsum2 Finset.univ)
  refine ⟨qRaw, hqRaw_mem, ?_⟩
  simp only [map_sub, map_mul, map_pow, map_sum, htA_loc, hX, hRA_L]
  have hterm1 : PowerSeries.X ^ (NR + vR) *
        (nodeToLeft K D.he (D.nodeLocHom i hi uA) *
          nodeToLeft K D.he (D.nodeLocHom i hi (y r))) =
      PowerSeries.X ^ NR *
        (∑ s' : Fin M, PowerSeries.map HahnSeries.C ((P_ps * MuA_ps) r s') *
          nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ))) +
      (PowerSeries.X ^ NR * (nodeToLeft K D.he (D.nodeLocHom i hi uA) * qP r +
        ∑ s : Fin M, PowerSeries.map HahnSeries.C (P_ps r s) * qMuA s)) * hTilde := by
    have h1 : PowerSeries.X ^ vR * (nodeToLeft K D.he (D.nodeLocHom i hi uA) *
        nodeToLeft K D.he (D.nodeLocHom i hi (y r))) =
      (∑ s' : Fin M, PowerSeries.map HahnSeries.C ((P_ps * MuA_ps) r s') *
        nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ))) +
      (nodeToLeft K D.he (D.nodeLocHom i hi uA) * qP r +
        ∑ s : Fin M, PowerSeries.map HahnSeries.C (P_ps r s) * qMuA s) * hTilde := by
      rw [mul_left_comm, hP_eq r, mul_add, Finset.mul_sum]
      have h2 : ∀ s : Fin M,
          nodeToLeft K D.he (D.nodeLocHom i hi uA) *
            (PowerSeries.map HahnSeries.C (P_ps r s) *
              nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) =
          (∑ s' : Fin M, PowerSeries.map HahnSeries.C (P_ps r s * MuA_ps s s') *
            nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ))) +
          (PowerSeries.map HahnSeries.C (P_ps r s) * qMuA s) * hTilde := fun s ↦ by
        rw [mul_left_comm, hMuA_spec s, mul_add, Finset.mul_sum]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun s' _ ↦ by rw [map_mul, mul_assoc])
          (mul_assoc _ _ _).symm
      rw [Finset.sum_congr rfl fun s _ ↦ h2 s, Finset.sum_add_distrib, Finset.sum_comm]
      have hsum_mat : ∑ s' : Fin M, ∑ s : Fin M,
            PowerSeries.map HahnSeries.C (P_ps r s * MuA_ps s s') *
              nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ)) =
          ∑ s' : Fin M, PowerSeries.map HahnSeries.C ((P_ps * MuA_ps) r s') *
            nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ)) := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]; rfl
      rw [hsum_mat, ← Finset.sum_mul, add_assoc]
      exact congrArg₂ (· + ·) rfl (by rw [add_mul, mul_assoc, add_comm])
    rw [pow_add, mul_assoc, h1, mul_add, mul_assoc]
  have hterm2 : ∑ t : Fin M, PowerSeries.map HahnSeries.C (R_ps r t) *
        (PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y t))) =
      (∑ s' : Fin M, PowerSeries.map HahnSeries.C ((R_ps * P_ps) r s') *
        nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ))) +
      (∑ t : Fin M, PowerSeries.map HahnSeries.C (R_ps r t) * qP t) * hTilde := by
    have h1 : ∀ t : Fin M,
        PowerSeries.map HahnSeries.C (R_ps r t) *
          (PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y t))) =
        (∑ s' : Fin M, PowerSeries.map HahnSeries.C (R_ps r t * P_ps t s') *
          nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ))) +
        (PowerSeries.map HahnSeries.C (R_ps r t) * qP t) * hTilde := fun t ↦ by
      rw [hP_eq t, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun s' _ ↦ by rw [map_mul, mul_assoc])
        (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun t _ ↦ h1 t, Finset.sum_add_distrib, Finset.sum_comm]
    have hsum_mat : ∑ s' : Fin M, ∑ t : Fin M,
          PowerSeries.map HahnSeries.C (R_ps r t * P_ps t s') *
            nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ)) =
        ∑ s' : Fin M, PowerSeries.map HahnSeries.C ((R_ps * P_ps) r s') *
          nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ)) := by
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]; rfl
    rw [hsum_mat, ← Finset.sum_mul]
  have hmatch : PowerSeries.X ^ NR *
        (∑ s' : Fin M, PowerSeries.map HahnSeries.C ((P_ps * MuA_ps) r s') *
          nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ))) =
      ∑ s' : Fin M, PowerSeries.map HahnSeries.C ((R_ps * P_ps) r s') *
        nodeWeightedBasisElem K D.e Δ (-mR + (s'.1 : ℤ)) := by
    rw [hR_ps_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  rw [hterm1, hterm2, hmatch, add_sub_add_left_eq_sub, ← sub_mul]

/-- Helper for Step 6 of the nodal slope-jump proof: given any Laurent-series matrix `R_L`
satisfying `R_L * P_L = P_L * MuA_L`, proves that multiplication by `uA = D.nodeCoordU i hi` on
the Artinian quotient `A_S` acts on `φ (y r)` via `R_L`. -/
private theorem nodeAction_quot_action {a : D.finChart} (ha : a ≠ 0) (i : ℕ) (hi : i + 1 < D.g)
    {vL vR : ℕ} {Δ mL mR : ℤ} {hTilde : PowerSeries (LaurentSeries K)}
    (hh_eq : nodeToLeft K D.he (D.nodeLocHom i hi a) = PowerSeries.X ^ vL * hTilde)
    (S : Finset (Place (LaurentSeries K) D.F))
    (hS_sub : ∀ Q ∈ S, D.spec Q = .node i hi)
    (hS_xF : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q)
    (n : Place (LaurentSeries K) D.F → ℕ)
    (hn_eq : ∀ Q ∈ S, (n Q : ℤ) = Q.ord a.1)
    (MuA_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (qMuA : Fin (mL + mR).toNat → PowerSeries (LaurentSeries K))
    (hqMuA_mem : ∀ r, nodeWeightedMem D.e 0 (qMuA r))
    (hMuA_spec : ∀ r,
      nodeToLeft K D.he (D.nodeLocHom i hi (D.nodeCoordU i hi)) *
        nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
        (∑ s, PowerSeries.map HahnSeries.C (MuA_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qMuA r * hTilde)
    (y : Fin (mL + mR).toNat → D.finChart)
    (P_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (qP : Fin (mL + mR).toNat → PowerSeries (LaurentSeries K))
    (hqP_mem : ∀ r, nodeWeightedMem D.e 0 (qP r))
    (hP_eq : ∀ r,
      PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y r)) =
        (∑ s, PowerSeries.map HahnSeries.C (P_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qP r * hTilde)
    (R_L : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (LaurentSeries K))
    (hRP_eq : R_L * P_ps.map (HahnSeries.ofPowerSeries ℤ K) =
      P_ps.map (HahnSeries.ofPowerSeries ℤ K) * MuA_ps.map (HahnSeries.ofPowerSeries ℤ K)) :
    let _ : ∀ Q : S, Algebra (LaurentSeries K) (Q.1.integers ⧸ placePowIdeal Q.1 (n Q.1)) :=
      fun _ ↦ Ideal.Quotient.algebra (LaurentSeries K)
    let A_S := ∀ Q : S, Q.1.integers ⧸ placePowIdeal Q.1 (n Q.1)
    let φ : D.finChart →+* A_S :=
      RingHom.pi fun Q : S ↦
        (Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1))).comp
          (RingHom.codRestrict (D.finChart.subtype) Q.1.integers fun z ↦
            (D.finChart_le_placeSpecSubring (hS_xF Q.1 Q.2) z.2).1)
    ∀ r : Fin (mL + mR).toNat,
      φ (D.nodeCoordU i hi) * φ (y r) = ∑ t : Fin (mL + mR).toNat, R_L r t • φ (y t) := by
  classical
  intro _ A_S φ r
  let toL : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
  let uA : D.finChart := D.nodeCoordU i hi
  let M : ℕ := (mL + mR).toNat
  let P_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := P_ps.map toL
  let MuA_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := MuA_ps.map toL
  obtain ⟨NR, R_fn, hR_fn⟩ := exists_clear_denom_laurent (fun rs : Fin M × Fin M ↦ R_L rs.1 rs.2)
  let R_ps : Matrix (Fin M) (Fin M) (PowerSeries K) := Matrix.of fun r t ↦ R_fn (r, t)
  have hR_ps_eq : ∀ r t : Fin M,
      toL (R_ps r t) = HahnSeries.single (NR : ℤ) (1 : K) * R_L r t := fun r t ↦ hR_fn (r, t)
  have hR_ps_mul : R_ps * P_ps = ((PowerSeries.X : PowerSeries K) ^ NR) • (P_ps * MuA_ps) := by
    refine Matrix.ext fun r s ↦ ?_
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change toL ((R_ps * P_ps) r s) =
      toL ((((PowerSeries.X : PowerSeries K) ^ NR) • (P_ps * MuA_ps)) r s)
    have hLHS : toL ((R_ps * P_ps) r s) =
        HahnSeries.single (NR : ℤ) (1 : K) * (R_L * P_L) r s := by
      simp only [Matrix.mul_apply, map_sum, map_mul, hR_ps_eq, Finset.mul_sum, P_L,
        Matrix.map_apply]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hRHS : toL ((((PowerSeries.X : PowerSeries K) ^ NR) • (P_ps * MuA_ps)) r s) =
        HahnSeries.single (NR : ℤ) (1 : K) * (P_L * MuA_L) r s := by
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.mul_apply, map_sum,
        P_L, MuA_L, Matrix.map_apply]
      rw [show toL ((PowerSeries.X : PowerSeries K) ^ NR) =
        HahnSeries.single (NR : ℤ) (1 : K) from ofPowerSeries_X_pow (K := K) NR]
    rw [hLHS, hRHS, hRP_eq]
  let tA : D.finChart :=
    ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
      ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  have htA_loc : D.nodeLocHom i hi tA = nodeScalar K D.e PowerSeries.X :=
    D.nodeLocHom_powerSeries i hi PowerSeries.X
  have htA_val : tA.1 = algebraMap (LaurentSeries K) D.F (HahnSeries.single (1 : ℤ) (1 : K)) := by
    change D.toF (algebraMap (PowerSeries K) _ PowerSeries.X) = _
    rw [twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ PowerSeries.X,
      HahnSeries.ofPowerSeries_X]
  have htA_ne : tA.1 ≠ 0 := by
    rw [htA_val]
    exact (map_ne_zero (algebraMap (LaurentSeries K) D.F)).mpr
      (HahnSeries.single_ne_zero one_ne_zero)
  have hkrull_vanish : ∀ (z : D.finChart) (qRaw : PowerSeries (LaurentSeries K)),
      nodeWeightedMem D.e 0 qRaw →
      nodeToLeft K D.he (D.nodeLocHom i hi z) = qRaw * hTilde →
      ∀ Q ∈ S, z.1 = 0 ∨ (n Q : ℤ) ≤ Q.ord z.1 := by
    intro z qRaw hqRaw hL_eq Q hQS
    by_cases hz0 : z.1 = 0
    · exact Or.inl hz0
    · right
      have hX : nodeToLeft K D.he (nodeScalar K D.e PowerSeries.X) = PowerSeries.X := by
        refine (twistedNodeToLeft_nodeScalar D.he D.u₀ PowerSeries.X).trans ?_
        rw [PowerSeries.map_X]
      have hdiv : ∃ q : nodeSubring K D.e,
          D.nodeLocHom i hi (tA ^ vL * z) = q * D.nodeLocHom i hi a := by
        obtain ⟨q, hqL⟩ := exists_nodeSubring_of_weighted_zero D.he hqRaw
        refine ⟨q, injective_nodeToLeft K D.he ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, htA_loc, hX, hL_eq, hqL, hh_eq,
          mul_left_comm]
      have hprod_ne : (tA ^ vL * z).1 ≠ 0 := by
        change tA.1 ^ vL * z.1 ≠ 0
        exact mul_ne_zero (pow_ne_zero vL htA_ne) hz0
      have hQord := D.ord_ge_of_nodeLocHom_dvd i hi ha (hS_sub Q hQS) hdiv hprod_ne
      change Q.ord a.1 ≤ Q.ord (tA.1 ^ vL * z.1) at hQord
      rw [Q.ord_mul (pow_ne_zero vL htA_ne) hz0, Q.ord_pow,
        show Q.ord tA.1 = 0 by rw [htA_val]; exact Q.ord_algebraMap _, mul_zero, zero_add] at hQord
      rw [hn_eq Q hQS]; exact hQord
  have hφ_ps : ∀ c : PowerSeries K,
      φ ⟨D.toF (algebraMap (PowerSeries K) _ c), ⟨algebraMap (PowerSeries K) _ c, rfl⟩⟩ =
        algebraMap (LaurentSeries K) A_S (toL c) := fun c ↦ by
    funext Q
    change Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1)) ⟨D.toF (algebraMap (PowerSeries K) _ c),
        _⟩ = Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1))
          (algebraMap (LaurentSeries K) Q.1.integers (toL c))
    congr 1; apply Subtype.ext
    exact twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c
  have hφ_eq_zero_iff : ∀ z : D.finChart,
      φ z = 0 ↔ ∀ Q ∈ S, z.1 = 0 ∨ (n Q : ℤ) ≤ Q.ord z.1 := fun z ↦ by
    constructor
    · intro h0 Q hQS
      have hQ := congrFun h0 ⟨Q, hQS⟩
      exact (mem_placePowIdeal_iff Q (n Q) _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hQ)
    · intro hall; funext ⟨Q, hQS⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((mem_placePowIdeal_iff Q (n Q) _).mpr (hall Q hQS))
  let R_A : Fin M → D.finChart := fun t ↦
    ⟨D.toF (algebraMap (PowerSeries K) _ (R_ps r t)),
      ⟨algebraMap (PowerSeries K) _ (R_ps r t), rfl⟩⟩
  let diffA : D.finChart := tA ^ (NR + vR) * (uA * y r) - ∑ t : Fin M, R_A t * (tA ^ vR * y t)
  obtain ⟨qRaw, hqRaw_mem, hL_diff⟩ :=
    D.nodeAction_diff_div i hi MuA_ps qMuA hqMuA_mem hMuA_spec y P_ps qP hqP_mem hP_eq
      R_ps hR_ps_mul r
  have hdiff0 : φ diffA = 0 := (hφ_eq_zero_iff diffA).mpr <|
    hkrull_vanish diffA qRaw hqRaw_mem hL_diff
  have hφ_tA_pow : ∀ k : ℕ, φ (tA ^ k) =
      algebraMap (LaurentSeries K) A_S (HahnSeries.single (k : ℤ) (1 : K)) := fun k ↦ by
    rw [map_pow, hφ_ps, ← map_pow, ← map_pow]
    congr 1; exact ofPowerSeries_X_pow (K := K) k
  have h1 : φ (tA ^ (NR + vR)) * (φ uA * φ (y r)) =
      ∑ t : Fin M, φ (R_A t) * (φ (tA ^ vR) * φ (y t)) :=
    sub_eq_zero.mp (by simpa only [diffA, map_sub, map_mul, map_sum] using hdiff0)
  rw [hφ_tA_pow (NR + vR)] at h1
  have hRHS_eq : ∑ t : Fin M, φ (R_A t) * (φ (tA ^ vR) * φ (y t)) =
      algebraMap (LaurentSeries K) A_S (HahnSeries.single ((NR + vR : ℕ) : ℤ) (1 : K)) *
        ∑ t : Fin M, R_L r t • φ (y t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmul1 := (algebraMap (LaurentSeries K) A_S).map_mul
      (HahnSeries.single (NR : ℤ) (1 : K)) (R_L r t)
    have hsing : HahnSeries.single ((NR + vR : ℕ) : ℤ) (1 : K) =
        HahnSeries.single (NR : ℤ) (1 : K) * HahnSeries.single (vR : ℤ) (1 : K) := by
      rw [HahnSeries.single_mul_single, one_mul, Nat.cast_add]
    have hmul2 := (algebraMap (LaurentSeries K) A_S).map_mul
      (HahnSeries.single (NR : ℤ) (1 : K)) (HahnSeries.single (vR : ℤ) (1 : K))
    rw [hφ_ps (R_ps r t), hφ_tA_pow vR, hR_ps_eq r t, Algebra.smul_def, hmul1, hsing, hmul2]
    exact mul_mul_mul_comm _ _ _ _
  rw [hRHS_eq] at h1
  have hinv : algebraMap (LaurentSeries K) A_S
      (HahnSeries.single (-((NR + vR : ℕ) : ℤ)) (1 : K)) *
      algebraMap (LaurentSeries K) A_S (HahnSeries.single ((NR + vR : ℕ) : ℤ) (1 : K)) = 1 := by
    rw [← (algebraMap (LaurentSeries K) A_S).map_mul, HahnSeries.single_mul_single, one_mul,
      neg_add_cancel]
    simp [HahnSeries.single_zero_one]
  calc φ uA * φ (y r)
      = 1 * (φ uA * φ (y r)) := (one_mul _).symm
    _ = algebraMap (LaurentSeries K) A_S (HahnSeries.single (-((NR + vR : ℕ) : ℤ)) (1 : K)) *
          (algebraMap (LaurentSeries K) A_S (HahnSeries.single ((NR + vR : ℕ) : ℤ) (1 : K)) *
            (φ uA * φ (y r))) := by
        rw [← mul_assoc (algebraMap (LaurentSeries K) A_S _), hinv]
    _ = algebraMap (LaurentSeries K) A_S (HahnSeries.single (-((NR + vR : ℕ) : ℤ)) (1 : K)) *
          (algebraMap (LaurentSeries K) A_S (HahnSeries.single ((NR + vR : ℕ) : ℤ) (1 : K)) *
            ∑ t : Fin M, R_L r t • φ (y t)) := by rw [h1]
    _ = ∑ t : Fin M, R_L r t • φ (y t) := by rw [← mul_assoc, hinv, one_mul]

/-- Step 6–7 of the nodal slope-jump proof: transfers the conjugated matrix `P_L * MuA_L * P_L⁻¹`
to multiplication by `uA = D.nodeCoordU i hi` on `A_S = ∀ Q : S, Q.integers ⧸ (π_Q ^ n Q)` and
proves that `(MuA_ps.map toL).det` equals the product of local norms on `S`. -/
private theorem nodeAction_global_det {a : D.finChart} (ha : a ≠ 0) (i : ℕ) (hi : i + 1 < D.g)
    {vL vR : ℕ} {Δ mL mR : ℤ} {hTilde : PowerSeries (LaurentSeries K)}
    (hh_eq : nodeToLeft K D.he (D.nodeLocHom i hi a) = PowerSeries.X ^ vL * hTilde)
    (S : Finset (Place (LaurentSeries K) D.F))
    (hS_sub : ∀ Q ∈ S, D.spec Q = .node i hi)
    (hS_xF : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q)
    (n : Place (LaurentSeries K) D.F → ℕ)
    (hn_eq : ∀ Q ∈ S, (n Q : ℤ) = Q.ord a.1)
    (hMpos : 0 < (mL + mR).toNat)
    (hM_nat_eq : (mL + mR).toNat = ∑ Q ∈ S, n Q * Q.degree)
    (MuA_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (qMuA : Fin (mL + mR).toNat → PowerSeries (LaurentSeries K))
    (hqMuA_mem : ∀ r, nodeWeightedMem D.e 0 (qMuA r))
    (hMuA_spec : ∀ r,
      nodeToLeft K D.he (D.nodeLocHom i hi (D.nodeCoordU i hi)) *
        nodeWeightedBasisElem K D.e Δ (-mR + (r.1 : ℤ)) =
        (∑ s, PowerSeries.map HahnSeries.C (MuA_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qMuA r * hTilde)
    (y : Fin (mL + mR).toNat → D.finChart)
    (P_ps : Matrix (Fin (mL + mR).toNat) (Fin (mL + mR).toNat) (PowerSeries K))
    (qP : Fin (mL + mR).toNat → PowerSeries (LaurentSeries K))
    (hy : ∀ c : Fin (mL + mR).toNat → PowerSeries K, (∃ r, c r ≠ 0) →
      let z : D.F := ∑ r,
        algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1
      z ≠ 0 ∧ ∃ Q ∈ S, Q.ord z < (n Q : ℤ))
    (hqP_mem : ∀ r, nodeWeightedMem D.e 0 (qP r))
    (hP_eq : ∀ r,
      PowerSeries.X ^ vR * nodeToLeft K D.he (D.nodeLocHom i hi (y r)) =
        (∑ s, PowerSeries.map HahnSeries.C (P_ps r s) *
          nodeWeightedBasisElem K D.e Δ (-mR + (s.1 : ℤ))) + qP r * hTilde)
    (hP_det_ne : (P_ps.map (HahnSeries.ofPowerSeries ℤ K)).det ≠ 0) :
    let toL : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
    let uA : D.finChart := D.nodeCoordU i hi
    (MuA_ps.map toL).det = ∏ Q : S,
      (Algebra.norm (LaurentSeries K)
        (placeResidue Q.1 (D.finChart_le_placeSpecSubring (hS_xF Q.1 Q.2) uA.2).1)) ^ (n Q.1) := by
  classical
  intro toL uA
  let M : ℕ := (mL + mR).toNat
  let P_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := P_ps.map toL
  let MuA_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := MuA_ps.map toL
  let R_L : Matrix (Fin M) (Fin M) (LaurentSeries K) := P_L * MuA_L * P_L⁻¹
  have hP_unit : IsUnit P_L.det := isUnit_iff_ne_zero.mpr hP_det_ne
  have hRP_eq : R_L * P_L = P_L * MuA_L := by
    dsimp only [R_L]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P_L hP_unit, Matrix.mul_one]
  let _ : ∀ Q : Place (LaurentSeries K) D.F,
      Algebra (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q (n Q)) :=
    fun Q ↦ Ideal.Quotient.algebra (LaurentSeries K)
  have _ : ∀ Q : Place (LaurentSeries K) D.F,
      FiniteDimensional (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q (n Q)) := fun Q ↦
    (placeQuot_finrank_and_det D.isFunctionField Q (n Q) 0).1
  let A_S := ∀ Q : S, Q.1.integers ⧸ placePowIdeal Q.1 (n Q.1)
  let φ : D.finChart →+* A_S :=
    RingHom.pi fun Q : S ↦
      (Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1))).comp
        (RingHom.codRestrict (D.finChart.subtype) Q.1.integers fun z ↦
          (D.finChart_le_placeSpecSubring (hS_xF Q.1 Q.2) z.2).1)
  have hφ_ps : ∀ c : PowerSeries K,
      φ ⟨D.toF (algebraMap (PowerSeries K) _ c), ⟨algebraMap (PowerSeries K) _ c, rfl⟩⟩ =
        algebraMap (LaurentSeries K) A_S (toL c) := fun c ↦ by
    funext Q
    change Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1)) ⟨D.toF (algebraMap (PowerSeries K) _ c),
        _⟩ = Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1))
          (algebraMap (LaurentSeries K) Q.1.integers (toL c))
    congr 1; apply Subtype.ext
    exact twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c
  have hφ_eq_zero_iff : ∀ z : D.finChart,
      φ z = 0 ↔ ∀ Q ∈ S, z.1 = 0 ∨ (n Q : ℤ) ≤ Q.ord z.1 := fun z ↦ by
    constructor
    · intro h0 Q hQS
      have hQ := congrFun h0 ⟨Q, hQS⟩
      exact (mem_placePowIdeal_iff Q (n Q) _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hQ)
    · intro hall; funext ⟨Q, hQS⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((mem_placePowIdeal_iff Q (n Q) _).mpr (hall Q hQS))
  have hφ_action : ∀ r : Fin M, φ uA * φ (y r) = ∑ t : Fin M, R_L r t • φ (y t) :=
    D.nodeAction_quot_action ha i hi hh_eq S hS_sub hS_xF n hn_eq MuA_ps qMuA hqMuA_mem
      hMuA_spec y P_ps qP hqP_mem hP_eq R_L hRP_eq
  have hfr_comp : ∀ Q : S, Module.finrank (LaurentSeries K)
      (Q.1.integers ⧸ placePowIdeal Q.1 (n Q.1)) = n Q.1 * Q.1.degree := fun Q ↦
    (placeQuot_finrank_and_det D.isFunctionField Q.1 (n Q.1)
      ⟨uA.1, (D.finChart_le_placeSpecSubring (hS_xF Q.1 Q.2) uA.2).1⟩).2.1
  have hfr_AS : Module.finrank (LaurentSeries K) A_S = M := by
    have h1 : Module.finrank (LaurentSeries K) A_S =
        ∑ Q : S, Module.finrank (LaurentSeries K) (Q.1.integers ⧸ placePowIdeal Q.1 (n Q.1)) :=
      Module.finrank_pi_fintype (LaurentSeries K)
    rw [h1]
    change _ = (mL + mR).toNat
    rw [hM_nat_eq, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun Q _ ↦ hfr_comp Q
  have hli_φy : LinearIndependent (LaurentSeries K) (fun r : Fin M ↦ φ (y r)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    by_contra hne
    have hex : ∃ r : Fin M, v r ≠ 0 := by
      by_contra hall; push Not at hall; exact hne fun r ↦ hall r
    obtain ⟨Nv, c, hc_eq⟩ := exists_clear_denom_laurent v
    have hc_ne : ∃ r : Fin M, c r ≠ 0 := by
      obtain ⟨r, hr⟩ := hex
      refine ⟨r, fun h0 ↦ ?_⟩
      have := hc_eq r; rw [h0, map_zero] at this
      exact mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) hr this.symm
    let cA : Fin M → D.finChart := fun r ↦
      ⟨D.toF (algebraMap (PowerSeries K) _ (c r)), ⟨algebraMap (PowerSeries K) _ (c r), rfl⟩⟩
    let zA : D.finChart := ∑ r : Fin M, cA r * y r
    have hφz0 : φ zA = 0 := by
      simp only [zA, cA, map_sum, map_mul, hφ_ps]
      have hterm : ∀ r : Fin M,
          algebraMap (LaurentSeries K) A_S (toL (c r)) * φ (y r) =
            algebraMap (LaurentSeries K) A_S (HahnSeries.single (Nv : ℤ) (1 : K)) *
              (v r • φ (y r)) := fun r ↦ by
        rw [show toL (c r) = HahnSeries.single (Nv : ℤ) (1 : K) * v r from hc_eq r,
          (algebraMap (LaurentSeries K) A_S).map_mul, Algebra.smul_def, mul_assoc]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, hv, mul_zero]
    obtain ⟨hz_ne, Q, hQS, hQ_lt⟩ := hy c hc_ne
    have hzA_val : zA.1 = ∑ r : Fin M,
        algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1 := by
      simp [zA, cA, twistedChainRingToField_algebraMap]
    have hge := ((hφ_eq_zero_iff zA).mp hφz0 Q hQS).resolve_left (hzA_val ▸ hz_ne)
    rw [hzA_val] at hge
    exact not_lt_of_ge hge hQ_lt
  have _ : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  let bA : Module.Basis (Fin M) (LaurentSeries K) A_S :=
    basisOfLinearIndependentOfCardEqFinrank hli_φy (by rw [Fintype.card_fin, hfr_AS])
  have hbA_apply : ∀ r : Fin M, bA r = φ (y r) := fun r ↦ by simp [bA]
  have htoMat : LinearMap.toMatrix bA bA (LinearMap.mulLeft (LaurentSeries K) (φ uA)) =
      R_L.transpose := by
    refine Matrix.ext fun t r ↦ ?_
    have hsum_apply : ∀ (s : Finset (Fin M)) (f : Fin M → Fin M →₀ LaurentSeries K),
        (∑ x ∈ s, f x) t = ∑ x ∈ s, f x t := fun s f ↦ by simp
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hbA_apply r, hφ_action r,
      map_sum, hsum_apply]
    refine (Finset.sum_eq_single t (fun t' _ hne ↦ ?_) (by simp)).trans ?_
    · rw [map_smul, Finsupp.smul_apply, ← hbA_apply t', bA.repr_self, Finsupp.single_apply]
      simp [hne]
    · rw [map_smul, Finsupp.smul_apply, ← hbA_apply t, bA.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]; rfl
  have hdet_local : LinearMap.det (LinearMap.mulLeft (LaurentSeries K) (φ uA)) = MuA_L.det := by
    rw [← LinearMap.det_toMatrix bA, htoMat, Matrix.det_transpose]
    dsimp only [R_L]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_assoc,
      mul_comm _ P_L.det⁻¹, ← mul_assoc P_L.det, mul_inv_cancel₀ hP_det_ne, one_mul]
  have hdet_global : LinearMap.det (LinearMap.mulLeft (LaurentSeries K) (φ uA)) =
      ∏ Q : S, (Algebra.norm (LaurentSeries K)
        (placeResidue Q.1 (D.finChart_le_placeSpecSubring (hS_xF Q.1 Q.2) uA.2).1)) ^ (n Q.1) := by
    let uQ : ∀ Q : Place (LaurentSeries K) D.F, Q.integers := fun Q ↦
      if hQ : Q ∈ S then ⟨uA.1, (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1⟩ else 0
    let fQ : ∀ Q : Place (LaurentSeries K) D.F,
        (Q.integers ⧸ placePowIdeal Q (n Q)) →ₗ[LaurentSeries K]
          (Q.integers ⧸ placePowIdeal Q (n Q)) := fun Q ↦
      LinearMap.mulLeft (LaurentSeries K) (Ideal.Quotient.mk (placePowIdeal Q (n Q)) (uQ Q))
    have hmul_eq : LinearMap.mulLeft (LaurentSeries K) (φ uA) =
        LinearMap.pi (fun Q : S ↦ (fQ Q.1).comp (LinearMap.proj Q)) := by
      refine LinearMap.ext fun v ↦ funext fun Q ↦ ?_
      change (φ uA) Q * v Q = Ideal.Quotient.mk (placePowIdeal Q.1 (n Q.1)) (uQ Q.1) * v Q
      simp only [uQ, Q.2, ↓reduceDIte]
      rfl
    rw [hmul_eq, det_pi_dep S (fun Q ↦ Q.integers ⧸ placePowIdeal Q (n Q)) fQ,
      ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    have hd := (placeQuot_finrank_and_det D.isFunctionField Q.1 (n Q.1) (uQ Q.1)).2.2
    simpa only [fQ, uQ, Q.2, ↓reduceDIte] using hd
  rw [← hdet_local, hdet_global]

/-- **Nodal slope-jump identity on `D.finChart`**: for every nonzero `a ∈ D.finChart` and every
node `(i, hi : i + 1 < D.g)`, the jump in `T`-valuation across the node equals
`-e * p.ord (a_{i+1})` plus the weighted sum of `Q.ord a * Q.degree * D.nodePos i hi Q` over
places specializing to the node. -/
theorem order_sub_order_finChart {a : D.finChart} (ha : a ≠ 0) (i : ℕ) (hi : i + 1 < D.g) :
    (((D.eval ⟨i + 1, hi⟩ a.1).order - (D.eval ⟨i, by omega⟩ a.1).order : ℤ) : ℚ) =
      -(D.e : ℚ) * (D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff : ℚ) +
        sumWhere
          (Divisor.principal D.isFunctionField (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
          (fun Q ↦ D.spec Q = .node i hi)
          (fun Q ↦ ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q) := by
  classical
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  let iL : Fin D.g := ⟨i, by omega⟩
  let iR : Fin D.g := ⟨i + 1, hi⟩
  let h : nodeSubring K D.e := D.nodeLocHom i hi a
  obtain ⟨hh_ne, hvL_cast, hvR_cast, hvL_spec, hvR_spec, hmL_eq, hmR_eq, hmLR_nn⟩ :=
    D.nodeLocHom_boundary_orders i hi ha
  let vL : ℕ := (D.eval iL a.1).order.toNat
  let vR : ℕ := (D.eval iR a.1).order.toNat
  let mL : ℤ := (PowerSeries.coeff vL (nodeToLeft K D.he h)).order
  let mR : ℤ := (PowerSeries.coeff vR (nodeToRight K D.he h)).order
  let Δ : ℤ := (vR : ℤ) - (vL : ℤ)
  let S : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support.filter
      (fun Q ↦ D.spec Q = .node i hi)
  have hS_sub : ∀ Q ∈ S, D.spec Q = .node i hi := fun Q hQ ↦ (Finset.mem_filter.mp hQ).2
  have hS_xF : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q := fun Q hQ ↦
    (D.placeSpecRes_fin_of_spec_node (hS_sub Q hQ)).1
  have hS_ord_nn : ∀ Q ∈ S, 0 ≤ Q.ord a.1 := fun Q hQ ↦
    Q.mem_integers_iff_ord_nonneg.mp (D.finChart_le_placeSpecSubring (hS_xF Q hQ) a.2).1
  let n : Place (LaurentSeries K) D.F → ℕ := fun Q ↦ (Q.ord a.1).toNat
  have hn_eq : ∀ Q ∈ S, (n Q : ℤ) = Q.ord a.1 := fun Q hQ ↦ Int.toNat_of_nonneg (hS_ord_nn Q hQ)
  let M : ℕ := (mL + mR).toNat
  have hM_eq_sum : (M : ℤ) = ∑ Q ∈ S, Q.ord a.1 * (Q.degree : ℤ) := by
    have hnode := D.ord_lead_node a.1 ha1 i hi
    have hcast : (M : ℤ) = mL + mR := Int.toNat_of_nonneg hmLR_nn
    rw [hcast]
    dsimp only [mL, mR]
    rw [hmL_eq, hmR_eq, hnode]
    rfl
  have hM_nat_eq : M = ∑ Q ∈ S, n Q * Q.degree := by
    have h1 : (M : ℤ) = ((∑ Q ∈ S, n Q * Q.degree : ℕ) : ℤ) := by
      rw [hM_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun Q hQ ↦ by
        rw [Nat.cast_mul, hn_eq Q hQ]
    exact_mod_cast h1
  obtain ⟨vL', vR', mL', mR', hTilde, hh_eq', hvL'', hvR'', hmL'', hmR'', _,
      hhTilde_mem', hstrict', hmid', hLne', hRne'⟩ :=
    nodeSubring_boundary_data D.he hh_ne
  have hvL_eq : vL' = vL := by
    rcases lt_trichotomy vL' vL with hlt | heq | hgt
    · exact absurd (hvL_spec.2 vL' hlt) hvL''.1
    · exact heq
    · exact absurd (hvL''.2 vL hgt) hvL_spec.1
  have hvR_eq : vR' = vR := by
    rcases lt_trichotomy vR' vR with hlt | heq | hgt
    · exact absurd (hvR_spec.2 vR' hlt) hvR''.1
    · exact heq
    · exact absurd (hvR''.2 vR hgt) hvR_spec.1
  subst hvL_eq; subst hvR_eq
  have hmL_eq' : mL' = mL := hmL''
  have hmR_eq' : mR' = mR := hmR''
  subst hmL_eq'; subst hmR_eq'
  by_cases hM0 : M = 0
  · have hmLR0 : mL + mR = 0 := by omega
    rcases hstrict' with ⟨_, hΔ⟩ | ⟨hpos, _, _⟩
    · have hmL_neg : mL = -mR := by omega
      have hΔ_eq : Δ = -(D.e : ℤ) * mR := by dsimp only [Δ]; rw [hΔ, hmL_neg]; ring
      have hsum0 : ∑ Q ∈ S, ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q = 0 := by
        refine Finset.sum_eq_zero fun Q hQ ↦ ?_
        have hsum_nat : ∑ Q' ∈ S, n Q' * Q'.degree = 0 := by rw [← hM_nat_eq, hM0]
        have hterm0 : n Q * Q.degree = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum_nat) Q hQ
        have hdeg_pos : 0 < Q.degree := by
          have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
            Q.finiteDimensional_residueField D.isFunctionField
          rw [Q.degree_eq_finrank]
          exact Module.finrank_pos
        have hn0 : n Q = 0 := (mul_eq_zero.mp hterm0).resolve_right (by omega)
        have hord0 : Q.ord a.1 = 0 := by rw [← hn_eq Q hQ, hn0]; rfl
        simp [hord0]
      change (((D.eval iR a.1).order - (D.eval iL a.1).order : ℤ) : ℚ) =
        -(D.e : ℚ) * (D.p.ord (D.eval iR a.1).leadingCoeff : ℚ) +
          ∑ Q ∈ S, ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q
      rw [hsum0, add_zero, ← hvR_cast, ← hvL_cast, ← hmR_eq]
      change (Δ : ℚ) = -(D.e : ℚ) * (mR : ℚ)
      exact_mod_cast hΔ_eq
    · omega
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    have hstrict'' : 0 < mL + mR ∧ -(D.e : ℤ) * mR < Δ ∧ Δ < (D.e : ℤ) * mL :=
      hstrict'.resolve_left (fun h0 ↦ hM0 (by dsimp only [M]; rw [h0.1]; rfl))
    obtain ⟨MuA_ps, qMuA, hqMuA_mem, hMuA_spec, _, hMuA_ord⟩ :=
      D.nodeAction_matrix_exists i hi hhTilde_mem' hstrict'' hmid' hLne' hRne'
    obtain ⟨y, P_ps, qP, hy, hqP_mem, hP_eq, hP_det_ne⟩ :=
      D.nodeAction_basis_expansion ha i hi rfl hh_eq' hhTilde_mem' hstrict'' hmid' hLne' hRne'
        S hS_sub hS_xF n hn_eq hM_nat_eq
    have hdet_eq := D.nodeAction_global_det ha i hi hh_eq' S hS_sub hS_xF n hn_eq hMpos hM_nat_eq
      MuA_ps qMuA hqMuA_mem hMuA_spec y P_ps qP hy hqP_mem hP_eq hP_det_ne
    let uA : D.finChart := D.nodeCoordU i hi
    let normU : Place (LaurentSeries K) D.F → LaurentSeries K := fun Q ↦
      if hQ : Q ∈ S then
        Algebra.norm (LaurentSeries K)
          (placeResidue Q (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1)
      else 1
    have hdet_prod : (MuA_ps.map (HahnSeries.ofPowerSeries ℤ K)).det =
        ∏ Q ∈ S, normU Q ^ (n Q) := by
      rw [hdet_eq, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun Q _ ↦ ?_
      simp only [normU, Q.2, ↓reduceDIte]
    have hord_global : ((∏ Q ∈ S, normU Q ^ (n Q)).order : ℚ) =
        ∑ Q ∈ S, ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q := by
      have hfactor_ne : ∀ Q ∈ S, normU Q ^ (n Q) ≠ 0 := by
        intro Q hQ
        have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
          Q.finiteDimensional_residueField D.isFunctionField
        have hpos_b := D.nodePos_bounds (hS_sub Q hQ)
        have hr_ne : placeResidue Q (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1 ≠ 0 := by
          intro h0
          have hpos_def : D.nodePos i hi Q = laurentExtVal (K := K) (M := Q.ResidueField)
              (placeResidue Q (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1) := by
            change (if h : D.xF ∈ placeSpecSubring D.isFunctionField Q then
              laurentExtVal (K := K) (M := Q.ResidueField)
                (placeResidue Q (D.finChart_le_placeSpecSubring h (D.nodeCoordU i hi).2).1)
              else 0) = _
            simp only [hS_xF Q hQ, ↓reduceDIte, uA]
          rw [hpos_def, h0, laurentExtVal_zero] at hpos_b
          linarith [hpos_b.1]
        simp only [normU, hQ, ↓reduceDIte]
        exact pow_ne_zero (n Q) ((Algebra.norm_ne_zero_iff (R := LaurentSeries K)).mpr hr_ne)
      have hord_prod : ∀ T : Finset (Place (LaurentSeries K) D.F),
          (∀ Q ∈ T, normU Q ^ (n Q) ≠ 0) →
          (∏ Q ∈ T, normU Q ^ (n Q)).order = ∑ Q ∈ T, (normU Q ^ (n Q)).order := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp
        | cons Q T hQT ih =>
          intro hne
          rw [Finset.prod_cons, Finset.sum_cons,
            HahnSeries.order_mul (hne Q (Finset.mem_cons_self Q T))
              (Finset.prod_ne_zero_iff.mpr fun Q' hQ' ↦ hne Q' (Finset.mem_cons_of_mem hQ')),
            ih (fun Q' hQ' ↦ hne Q' (Finset.mem_cons_of_mem hQ'))]
      rw [hord_prod S hfactor_ne, Int.cast_sum]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
        Q.finiteDimensional_residueField D.isFunctionField
      have hpos_def : D.nodePos i hi Q = laurentExtVal (K := K) (M := Q.ResidueField)
          (placeResidue Q (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1) := by
        change (if h : D.xF ∈ placeSpecSubring D.isFunctionField Q then
          laurentExtVal (K := K) (M := Q.ResidueField)
            (placeResidue Q (D.finChart_le_placeSpecSubring h (D.nodeCoordU i hi).2).1)
          else 0) = _
        simp only [hS_xF Q hQ, ↓reduceDIte, uA]
      have hnorm_ne : normU Q ≠ 0 := by
        intro h0
        have hpos_b := D.nodePos_bounds (hS_sub Q hQ)
        have hr_ne : placeResidue Q (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1 ≠ 0 := by
          intro hr0; rw [hpos_def, hr0, laurentExtVal_zero] at hpos_b; linarith [hpos_b.1]
        simp only [normU, hQ, ↓reduceDIte] at h0
        exact ((Algebra.norm_ne_zero_iff (R := LaurentSeries K)).mpr hr_ne) h0
      have hpow_ord : ∀ k : ℕ, (normU Q ^ k).order = (k : ℤ) * (normU Q).order := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m hnorm_ne) hnorm_ne, ih]
          push_cast; ring
      rw [hpow_ord (n Q), Int.cast_mul, Int.cast_natCast, hpos_def]
      have hdeg_pos : (Q.degree : ℚ) ≠ 0 := by
        have hpos : 0 < Q.degree := by rw [Q.degree_eq_finrank]; exact Module.finrank_pos
        exact_mod_cast Nat.ne_of_gt hpos
      have hval_eq : laurentExtVal (K := K) (M := Q.ResidueField)
          (placeResidue Q (D.finChart_le_placeSpecSubring (hS_xF Q hQ) uA.2).1) =
          ((normU Q).order : ℚ) / (Q.degree : ℚ) := by
        simp only [normU, hQ, ↓reduceDIte]
        rw [Q.degree_eq_finrank]; rfl
      rw [hval_eq]
      have hord_cast : ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) = (n Q : ℚ) * (Q.degree : ℚ) := by
        rw [← hn_eq Q hQ]; push_cast; ring
      rw [hord_cast]
      field_simp [hdeg_pos]
    have hEq : ((Δ + (D.e : ℤ) * mR : ℤ) : ℚ) =
        ∑ Q ∈ S, ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q := by
      rw [← hMuA_ord, hdet_prod, hord_global]
    change (((D.eval iR a.1).order - (D.eval iL a.1).order : ℤ) : ℚ) =
      -(D.e : ℚ) * (D.p.ord (D.eval iR a.1).leadingCoeff : ℚ) +
        ∑ Q ∈ S, ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q
    rw [← hvR_cast, ← hvL_cast, ← hmR_eq]
    change (Δ : ℚ) = -(D.e : ℚ) * (mR : ℚ) +
      ∑ Q ∈ S, ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q
    push_cast at hEq ⊢
    linarith

/-- **Nodal slope-jump identity for arbitrary nonzero `f : D.F`**: extends
`order_sub_order_finChart` from `D.finChart` to `D.F = Frac(D.finChart)` by linearity of orders
and leading-coefficient valuations under quotients. -/
theorem order_sub_order (f : D.F) (hf : f ≠ 0) (i : ℕ) (hi : i + 1 < D.g) :
    (((D.eval ⟨i + 1, hi⟩ f).order - (D.eval ⟨i, by omega⟩ f).order : ℤ) : ℚ) =
      -(D.e : ℚ) * (D.p.ord (D.eval ⟨i + 1, hi⟩ f).leadingCoeff : ℚ) +
        sumWhere
          (Divisor.principal D.isFunctionField (Units.mk0 f hf)).support
          (fun Q ↦ D.spec Q = .node i hi)
          (fun Q ↦ ((Q.ord f * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q) := by
  classical
  obtain ⟨a, b, ha, hb, rfl⟩ := D.exists_finChart_div_eq hf
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  have hb1 : b.1 ≠ 0 := Subtype.coe_ne_coe.mpr hb
  have h1 := D.order_sub_order_finChart ha i hi
  have h2 := D.order_sub_order_finChart hb i hi
  let iL : Fin D.g := ⟨i, by omega⟩
  let iR : Fin D.g := ⟨i + 1, hi⟩
  have hord_div : ∀ k : Fin D.g,
      (D.eval k (a.1 / b.1)).order = (D.eval k a.1).order - (D.eval k b.1).order := fun k ↦ by
    have hmul : D.eval k (a.1 / b.1) * D.eval k b.1 = D.eval k a.1 := by
      rw [← map_mul, div_mul_cancel₀ _ hb1]
    have hord := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul (D.eval_ne_zero k hf) (D.eval_ne_zero k hb1)] at hord
    omega
  have hlead_div : (D.eval iR (a.1 / b.1)).leadingCoeff =
      (D.eval iR a.1).leadingCoeff / (D.eval iR b.1).leadingCoeff := by
    have hmul : (D.eval iR (a.1 / b.1)) * (D.eval iR b.1) = D.eval iR a.1 := by
      rw [← map_mul, div_mul_cancel₀ _ hb1]
    have hlc := congrArg HahnSeries.leadingCoeff hmul
    rw [HahnSeries.leadingCoeff_mul] at hlc
    exact eq_div_of_mul_eq (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero iR hb1)) hlc
  have hp_div : D.p.ord (D.eval iR (a.1 / b.1)).leadingCoeff =
      D.p.ord (D.eval iR a.1).leadingCoeff - D.p.ord (D.eval iR b.1).leadingCoeff := by
    rw [hlead_div, D.p.ord_div (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero iR ha1))
      (HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero iR hb1))]
  let S : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 (a.1 / b.1) hf)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support ∪
    (Divisor.principal D.isFunctionField (Units.mk0 b.1 hb1)).support
  have hsf := D.sumWhere_rat_principal_eq_of_subset hf (fun Q ↦ D.spec Q = .node i hi)
    (D.nodePos i hi) S (Finset.subset_union_left.trans Finset.subset_union_left)
  have hsa := D.sumWhere_rat_principal_eq_of_subset ha1 (fun Q ↦ D.spec Q = .node i hi)
    (D.nodePos i hi) S (Finset.subset_union_right.trans Finset.subset_union_left)
  have hsb := D.sumWhere_rat_principal_eq_of_subset hb1 (fun Q ↦ D.spec Q = .node i hi)
    (D.nodePos i hi) S Finset.subset_union_right
  have hsum_sub :
      sumWhere S (fun Q ↦ D.spec Q = .node i hi)
        (fun Q ↦ ((Q.ord (a.1 / b.1) * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q) =
      sumWhere S (fun Q ↦ D.spec Q = .node i hi)
        (fun Q ↦ ((Q.ord a.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q) -
      sumWhere S (fun Q ↦ D.spec Q = .node i hi)
        (fun Q ↦ ((Q.ord b.1 * (Q.degree : ℤ) : ℤ) : ℚ) * D.nodePos i hi Q) := by
    simp only [sumWhere_eq_sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Q.ord_div ha1 hb1]
    push_cast; ring
  rw [hord_div iR, hord_div iL, hp_div, hsf, hsum_sub, ← hsa, ← hsb]
  change ((((D.eval iR a.1).order - (D.eval iR b.1).order) -
      ((D.eval iL a.1).order - (D.eval iL b.1).order) : ℤ) : ℚ) = _
  push_cast at h1 h2 ⊢
  linarith

/-- Package `TwistedChainSpec` into a complete `EllipticChainSpec` specialization system over
`LaurentSeries K`. -/
noncomputable def toEllipticChainSpec :
    EllipticChainSpec D.hE D.p D.q D.e D.g D.isFunctionField where
  he := D.he
  hg := Nat.one_le_iff_ne_zero.mpr D.hg.ne
  eval := D.eval
  eval_scalar := D.eval_scalar
  spec := D.spec
  spec_ne_p := D.spec_ne_p
  spec_ne_q := D.spec_ne_q
  nodePos := D.nodePos
  nodePos_pos := fun _ _ _ h ↦ (D.nodePos_bounds h).1
  nodePos_lt := fun _ _ _ h ↦ (D.nodePos_bounds h).2
  ord_lead_smooth := D.ord_lead_smooth
  ord_lead_node := D.ord_lead_node
  order_sub_order := D.order_sub_order

@[simp]
theorem toEllipticChainSpec_eval (i : Fin D.g) :
    D.toEllipticChainSpec.eval i = D.eval i :=
  rfl

/-- **Gieseker–Petri injectivity on every twisted elliptic chain**: whenever `(p) - (q)` is
non-torsion on `E`, the Petri map `petriMap D_div K_div` is injective for every canonical divisor
`K_div` and every divisor `D_div` of `D.F = twistedChainField D.e D.u₀ D.g`. -/
theorem petri_injective
    (hnontors : ∀ m : ℤ, m ≠ 0 →
      ¬ (Place.orderSystem D.hE).LinearlyEquivalent
          (m • WeilDivisor.ofPoint D.p) (m • WeilDivisor.ofPoint D.q))
    (K_div : Divisor (LaurentSeries K) D.F)
    (hK : K_div.IsRiemannRochDivisor D.g)
    (D_div : Divisor (LaurentSeries K) D.F) :
    Function.Injective (Divisor.petriMap D_div K_div) :=
  EllipticChainSpec.ellipticChain_petri_injective D.toEllipticChainSpec
    (Nat.one_le_iff_ne_zero.mpr D.hg.ne) D.hpq hnontors K_div hK D_div

end SlopeSpec

end TwistedChainSpec

end AlgebraicGeometry
