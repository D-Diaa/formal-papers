module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Indefinite Positive Cones and Real K3 Lattice Geometry

Under standard Lean axioms, signature-$(p, q)$ real indefinite linear geometry, explicit isometric
discrete embedding
of `AlgebraicGeometry.k3Lattice`, and positive-cone homotopy theory built on `EuclideanSpace`,
`ContinuousMap.HomotopyEquiv`, and `ContractibleSpace`:

1. **Signature-$(p, q)$ real indefinite space and signature obstruction**:
   `IndefSpace p q`, its canonical symmetric nondegenerate continuous bilinear form `indefForm`,
   and the signature obstruction lemma `eq_zero_of_nonneg_orth_to_pos_frame`.
2. **Householder–Lorentz isometries and isometric K3 lattice embedding**:
   `indefLorentzIso` (explicit isometric involution mapping any non-isotropic vector to any vector
   of the same norm), `K3RealSpace := IndefSpace 3 19`, and the explicit isometric discrete
   embedding `k3RealEmbed : k3Lattice →ₗ[ℤ] K3RealSpace` (`indefForm_k3RealEmbed`,
   `k3RealEmbed_injective`, `finite_k3RealEmbed_norm_le`).
3. **Positive cones, ball complements, and half-cone contractibility**:
   `positiveCone`, `positiveConeAbove`, the explicit homotopy equivalence
   `positiveConeAboveHomotopyEquivSphere` with $S^{p-1}$, half-cones `positiveConePos`,
   `positiveConeNeg`, and `positiveConeNegAbove`, and their contractibility
   (`contractibleSpace_positiveConePos`, `contractibleSpace_positiveConeNeg`,
   `contractibleSpace_positiveConeNegAbove`).

## Main declarations

* `AlgebraicGeometry.IndefSpace`, `AlgebraicGeometry.indefForm`,
  `AlgebraicGeometry.eq_zero_of_nonneg_orth_to_pos_frame`,
  `AlgebraicGeometry.indefLorentzIso`, `AlgebraicGeometry.K3RealSpace`,
  `AlgebraicGeometry.k3RealEmbed`, `AlgebraicGeometry.indefForm_k3RealEmbed`,
  `AlgebraicGeometry.k3RealEmbed_injective`, `AlgebraicGeometry.finite_k3RealEmbed_norm_le`.
* `AlgebraicGeometry.positiveCone`, `AlgebraicGeometry.positiveConeAbove`,
  `AlgebraicGeometry.positiveConeAboveHomotopyEquivSphere`, `AlgebraicGeometry.positiveConePos`,
  `AlgebraicGeometry.positiveConeNeg`, `AlgebraicGeometry.positiveConeNegAbove`,
  `AlgebraicGeometry.contractibleSpace_positiveConePos`,
  `AlgebraicGeometry.contractibleSpace_positiveConeNeg`,
  `AlgebraicGeometry.contractibleSpace_positiveConeNegAbove`.
-/

public section

open Filter Module Topology ContinuousMap TauCeti
open scoped Matrix unitInterval

namespace AlgebraicGeometry

section TempUpstreamEnriquesCover
open TauCeti.IntegralLattice
/-- Temporary upstream stub for `--check-only` verification. -/
@[expose] noncomputable def k3BlockEquiv :
    k3Lattice ≃ₗ[ℤ]
      (hyperbolicPlane × hyperbolicPlane × hyperbolicPlane) ×
        (negativeTypeE₈RootLattice × negativeTypeE₈RootLattice) :=
  (orthogonalSumCarrierEquiv hyperbolicPlaneThree negativeE₈PairLattice).trans <|
    (((orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlaneTwo).trans
        ((LinearEquiv.refl ℤ hyperbolicPlane).prodCongr
          (orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlane))).prodCongr
      (orthogonalSumCarrierEquiv negativeTypeE₈RootLattice negativeTypeE₈RootLattice))

/-- Temporary upstream stub for `--check-only` verification. -/
theorem integralForm_k3Lattice_block_eq (x y : k3Lattice) :
    k3Lattice.integralForm x y =
      hyperbolicPlane.integralForm (k3BlockEquiv x).1.1 (k3BlockEquiv y).1.1 +
      hyperbolicPlane.integralForm (k3BlockEquiv x).1.2.1 (k3BlockEquiv y).1.2.1 +
      hyperbolicPlane.integralForm (k3BlockEquiv x).1.2.2 (k3BlockEquiv y).1.2.2 +
      negativeTypeE₈RootLattice.integralForm (k3BlockEquiv x).2.1 (k3BlockEquiv y).2.1 +
      negativeTypeE₈RootLattice.integralForm (k3BlockEquiv x).2.2 (k3BlockEquiv y).2.2 := by
  refine (integralForm_orthogonalSum hyperbolicPlaneThree negativeE₈PairLattice x y).trans ?_
  let xH := orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice x
  let yH := orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice y
  let xE := orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice x
  let yE := orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice y
  have hH : hyperbolicPlaneThree.integralForm xH yH = _ :=
    integralForm_orthogonalSum hyperbolicPlane hyperbolicPlaneTwo xH yH
  have hH2 : hyperbolicPlaneTwo.integralForm _ _ = _ :=
    integralForm_orthogonalSum hyperbolicPlane hyperbolicPlane
      (orthogonalSumSnd hyperbolicPlane hyperbolicPlaneTwo xH)
      (orthogonalSumSnd hyperbolicPlane hyperbolicPlaneTwo yH)
  have hE : negativeE₈PairLattice.integralForm xE yE = _ :=
    integralForm_orthogonalSum negativeTypeE₈RootLattice negativeTypeE₈RootLattice xE yE
  have hu₁ (z : k3Lattice) :
      orthogonalSumFst hyperbolicPlane hyperbolicPlaneTwo
        (orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice z) =
        (k3BlockEquiv z).1.1 :=
    (orthogonalSumFst_apply hyperbolicPlane hyperbolicPlaneTwo _).trans <|
      congrArg (fun t ↦ (orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlaneTwo t).1)
        (orthogonalSumFst_apply hyperbolicPlaneThree negativeE₈PairLattice z)
  have hu₂ (z : k3Lattice) :
      orthogonalSumFst hyperbolicPlane hyperbolicPlane
        (orthogonalSumSnd hyperbolicPlane hyperbolicPlaneTwo
          (orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice z)) =
        (k3BlockEquiv z).1.2.1 :=
    (orthogonalSumFst_apply hyperbolicPlane hyperbolicPlane _).trans <|
      congrArg (fun t ↦ (orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlane t).1) <|
        (orthogonalSumSnd_apply hyperbolicPlane hyperbolicPlaneTwo _).trans <|
          congrArg (fun t ↦ (orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlaneTwo t).2)
            (orthogonalSumFst_apply hyperbolicPlaneThree negativeE₈PairLattice z)
  have hu₃ (z : k3Lattice) :
      orthogonalSumSnd hyperbolicPlane hyperbolicPlane
        (orthogonalSumSnd hyperbolicPlane hyperbolicPlaneTwo
          (orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice z)) =
        (k3BlockEquiv z).1.2.2 :=
    (orthogonalSumSnd_apply hyperbolicPlane hyperbolicPlane _).trans <|
      congrArg (fun t ↦ (orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlane t).2) <|
        (orthogonalSumSnd_apply hyperbolicPlane hyperbolicPlaneTwo _).trans <|
          congrArg (fun t ↦ (orthogonalSumCarrierEquiv hyperbolicPlane hyperbolicPlaneTwo t).2)
            (orthogonalSumFst_apply hyperbolicPlaneThree negativeE₈PairLattice z)
  have he₁ (z : k3Lattice) :
      orthogonalSumFst negativeTypeE₈RootLattice negativeTypeE₈RootLattice
        (orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice z) =
        (k3BlockEquiv z).2.1 :=
    (orthogonalSumFst_apply negativeTypeE₈RootLattice negativeTypeE₈RootLattice _).trans <|
      congrArg (fun t ↦
        (orthogonalSumCarrierEquiv negativeTypeE₈RootLattice negativeTypeE₈RootLattice t).1)
        (orthogonalSumSnd_apply hyperbolicPlaneThree negativeE₈PairLattice z)
  have he₂ (z : k3Lattice) :
      orthogonalSumSnd negativeTypeE₈RootLattice negativeTypeE₈RootLattice
        (orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice z) =
        (k3BlockEquiv z).2.2 :=
    (orthogonalSumSnd_apply negativeTypeE₈RootLattice negativeTypeE₈RootLattice _).trans <|
      congrArg (fun t ↦
        (orthogonalSumCarrierEquiv negativeTypeE₈RootLattice negativeTypeE₈RootLattice t).2)
        (orthogonalSumSnd_apply hyperbolicPlaneThree negativeE₈PairLattice z)
  change hyperbolicPlaneThree.integralForm xH yH + negativeE₈PairLattice.integralForm xE yE = _
  rw [hH, hH2, hE, hu₁ x, hu₁ y, hu₂ x, hu₂ y, hu₃ x, hu₃ y, he₁ x, he₁ y, he₂ x, he₂ y]
  ring
end TempUpstreamEnriquesCover

/-! ### 1. Signature-$(p, q)$ real indefinite space and signature obstruction -/

/-- The canonical real vector space of indefinite signature $(p, q)$, modeled as the product
`EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)`. -/
abbrev IndefSpace (p q : ℕ) := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)

/-- The canonical symmetric nondegenerate bilinear form of signature $(p, q)$ on `IndefSpace p q`,
sending `(u₁, u₂)` and `(v₁, v₂)` to `⟨u₁, v₁⟩ - ⟨u₂, v₂⟩`. -/
@[expose] noncomputable def indefForm (p q : ℕ) : LinearMap.BilinForm ℝ (IndefSpace p q) :=
  LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ u.1 v.1 - inner ℝ u.2 v.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left,
      RCLike.conj_to_real]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right]; ring)

/-- Definitional unfolding of `indefForm`. -/
theorem indefForm_def (p q : ℕ) :
    indefForm p q = LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ u.1 v.1 - inner ℝ u.2 v.2)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left,
        RCLike.conj_to_real]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right]; ring) := rfl

@[simp, grind =] theorem indefForm_apply (p q : ℕ) (u v : IndefSpace p q) :
    indefForm p q u v = inner ℝ u.1 v.1 - inner ℝ u.2 v.2 := rfl

/-- The indefinite bilinear form `indefForm p q` is symmetric. -/
theorem isSymm_indefForm (p q : ℕ) : (indefForm p q).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ by
    simp only [indefForm_apply, real_inner_comm]

/-- Self-pairing formula `indefForm p q u u = ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2`. -/
@[grind =] theorem indefForm_self (p q : ℕ) (u : IndefSpace p q) :
    indefForm p q u u = ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2 := by
  simp only [indefForm_apply, real_inner_self_eq_norm_sq]

/-- The indefinite bilinear form `indefForm p q` is jointly continuous. -/
theorem continuous_indefForm (p q : ℕ) :
    Continuous (fun z : IndefSpace p q × IndefSpace p q ↦ indefForm p q z.1 z.2) :=
  (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).sub
    (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)))

/-- The indefinite bilinear form `indefForm p q` is nondegenerate. -/
theorem nondegenerate_indefForm (p q : ℕ) : (indefForm p q).Nondegenerate := by
  have hsep : (indefForm p q).SeparatingLeft := fun u hu ↦ by
    have h := hu (u.1, -u.2)
    simp only [indefForm_apply, inner_neg_right, sub_neg_eq_add, real_inner_self_eq_norm_sq] at h
    have h1 : ‖u.1‖ = 0 := by nlinarith [norm_nonneg u.1, norm_nonneg u.2]
    have h2 : ‖u.2‖ = 0 := by nlinarith [norm_nonneg u.1, norm_nonneg u.2]
    exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(isSymm_indefForm p q).eq]; exact hv u⟩

/-- **Signature obstruction lemma.** In `IndefSpace p q`, any vector `u` with nonnegative
self-pairing that is `indefForm`-orthogonal to a pairwise orthogonal positive $p$-frame must be
zero. -/
theorem eq_zero_of_nonneg_orth_to_pos_frame {p q : ℕ} {v : Fin p → IndefSpace p q}
    (hpos : ∀ i, 0 < indefForm p q (v i) (v i))
    (horth : ∀ i j, i ≠ j → indefForm p q (v i) (v j) = 0)
    {u : IndefSpace p q} (hu_orth : ∀ i, indefForm p q u (v i) = 0)
    (hu_nonneg : 0 ≤ indefForm p q u u) : u = 0 := by
  let f : Fin (p + 1) → EuclideanSpace ℝ (Fin p) := Fin.cases u.1 (fun i ↦ (v i).1)
  have hdep : ¬ LinearIndependent ℝ f := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hsum, ⟨k₀, hk₀⟩⟩ := hdep
  let c : ℝ := g 0
  let d : Fin p → ℝ := fun i ↦ g i.succ
  have hsum' : c • u.1 + ∑ i, d i • (v i).1 = 0 := by
    simpa [c, d, f, Fin.sum_univ_succ] using hsum
  let w : IndefSpace p q := c • u + ∑ i, d i • v i
  have hw1 : w.1 = 0 := by simpa [w, Prod.fst_sum] using hsum'
  have hw_le : indefForm p q w w ≤ 0 := by
    rw [indefForm_self, hw1, norm_zero, zero_pow two_ne_zero, zero_sub]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hw_eq : indefForm p q w w =
      c ^ 2 * indefForm p q u u + ∑ i, d i ^ 2 * indefForm p q (v i) (v i) := by
    have hsym := isSymm_indefForm p q
    have hu_orth' : ∀ i, indefForm p q (v i) u = 0 := fun i ↦ by rw [hsym.eq]; exact hu_orth i
    have hsum_left : indefForm p q (∑ i, d i • v i) w =
        ∑ i, d i ^ 2 * indefForm p q (v i) (v i) := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, map_add, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, hu_orth',
        mul_zero, zero_add]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [horth i j hj.symm, mul_zero, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      ring
    have hu_left : indefForm p q (c • u) w = c ^ 2 * indefForm p q u u := by
      simp only [w, map_add, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, hu_orth,
        mul_zero, Finset.sum_const_zero, add_zero]
      ring
    calc indefForm p q w w
        = indefForm p q (c • u) w + indefForm p q (∑ i, d i • v i) w := by
          simp [w]
      _ = c ^ 2 * indefForm p q u u + ∑ i, d i ^ 2 * indefForm p q (v i) (v i) := by
          rw [hu_left, hsum_left]
  have hterm_nonneg : ∀ i, 0 ≤ d i ^ 2 * indefForm p q (v i) (v i) :=
    fun i ↦ mul_nonneg (sq_nonneg _) (hpos i).le
  have hsum_eq : ∑ i, d i ^ 2 * indefForm p q (v i) (v i) = 0 := by
    have hcu : 0 ≤ c ^ 2 * indefForm p q u u := mul_nonneg (sq_nonneg _) hu_nonneg
    have hs : 0 ≤ ∑ i, d i ^ 2 * indefForm p q (v i) (v i) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    linarith
  have hd_zero : ∀ i, d i = 0 := fun i ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nonneg j)).mp hsum_eq i
      (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with hsq | hq
    · exact sq_eq_zero_iff.mp hsq
    · exact absurd hq (hpos i).ne'
  have hc_ne : c ≠ 0 := by
    intro hc0
    refine k₀.cases (motive := fun k ↦ g k ≠ 0 → False) (fun h ↦ h hc0)
      (fun i h ↦ h (hd_zero i)) hk₀
  have hu1 : u.1 = 0 := by
    have : c • u.1 = 0 := by simpa [hd_zero] using hsum'
    exact (smul_eq_zero.mp this).resolve_left hc_ne
  have hu2 : u.2 = 0 := by
    rw [indefForm_self, hu1, norm_zero, zero_pow two_ne_zero, zero_sub] at hu_nonneg
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u.2])
  exact Prod.ext hu1 hu2

/-! ### 2. Householder–Lorentz reflections and isometric K3 lattice embedding -/

/-- Householder–Lorentz reflection across `w^⊥` for a non-isotropic vector `w : IndefSpace p q`. -/
private noncomputable def lorentzRefl {p q : ℕ} (w : IndefSpace p q) :
    IndefSpace p q →ₗ[ℝ] IndefSpace p q where
  toFun x := x - (2 * indefForm p q x w / indefForm p q w w) • w
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub,
      smul_smul]; congr 2; ring

private lemma lorentzRefl_apply {p q : ℕ} (w x : IndefSpace p q) :
    lorentzRefl w x = x - (2 * indefForm p q x w / indefForm p q w w) • w := rfl

private lemma lorentzRefl_involutive {p q : ℕ} {w : IndefSpace p q}
    (hw : indefForm p q w w ≠ 0) (x : IndefSpace p q) :
    lorentzRefl w (lorentzRefl w x) = x := by
  rw [lorentzRefl_apply, lorentzRefl_apply]
  have hsub : indefForm p q (x - (2 * indefForm p q x w / indefForm p q w w) • w) w =
      indefForm p q x w - 2 * indefForm p q x w / indefForm p q w w * indefForm p q w w := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 : 2 * (indefForm p q x w - 2 * indefForm p q x w / indefForm p q w w *
      indefForm p q w w) / indefForm p q w w = -(2 * indefForm p q x w / indefForm p q w w) := by
    field_simp [hw]; ring
  rw [hsub, h1, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma indefForm_lorentzRefl {p q : ℕ} {w : IndefSpace p q}
    (hw : indefForm p q w w ≠ 0) (x y : IndefSpace p q) :
    indefForm p q (lorentzRefl w x) (lorentzRefl w y) = indefForm p q x y := by
  have hsym := isSymm_indefForm p q
  simp only [lorentzRefl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hsym.eq w y]
  field_simp [hw]; ring

private lemma lorentzIso_plus_ne_zero {p q : ℕ} {e u : IndefSpace p q}
    (he : indefForm p q e e ≠ 0) (heu : indefForm p q e e = indefForm p q u u)
    (h : ¬ indefForm p q (u - e) (u - e) ≠ 0) : indefForm p q (u + e) (u + e) ≠ 0 := by
  have hsym := isSymm_indefForm p q
  have h0 : indefForm p q (u - e) (u - e) = 0 := not_ne_iff.mp h
  have hsum : indefForm p q (u - e) (u - e) + indefForm p q (u + e) (u + e) =
      4 * indefForm p q e e := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hsym.eq e u, heu]; ring
  intro hpl; rw [h0, hpl, add_zero] at hsum; exact he (by linarith)

/-- Explicit isometric linear involution of `IndefSpace p q` mapping `e` to `u` when
`indefForm p q e e = indefForm p q u u ≠ 0`. -/
noncomputable def indefLorentzIso {p q : ℕ} (e u : IndefSpace p q)
    (he : indefForm p q e e ≠ 0) (heu : indefForm p q e e = indefForm p q u u) :
    IndefSpace p q ≃ₗ[ℝ] IndefSpace p q :=
  if h : indefForm p q (u - e) (u - e) ≠ 0 then
    LinearEquiv.ofInvolutive (lorentzRefl (u - e)) (lorentzRefl_involutive h)
  else
    LinearEquiv.ofInvolutive (-lorentzRefl (u + e)) fun x ↦ by
      simp only [LinearMap.neg_apply, map_neg, neg_neg,
        lorentzRefl_involutive (lorentzIso_plus_ne_zero he heu h)]

/-- Explicit formula for `indefLorentzIso e u he heu x`. -/
theorem indefLorentzIso_def {p q : ℕ} (e u : IndefSpace p q)
    (he : indefForm p q e e ≠ 0) (heu : indefForm p q e e = indefForm p q u u)
    (x : IndefSpace p q) :
    indefLorentzIso e u he heu x =
      if indefForm p q (u - e) (u - e) ≠ 0 then
        x - (2 * indefForm p q x (u - e) / indefForm p q (u - e) (u - e)) • (u - e)
      else
        -(x - (2 * indefForm p q x (u + e) / indefForm p q (u + e) (u + e)) • (u + e)) := by
  unfold indefLorentzIso
  split_ifs <;> rfl

/-- `indefLorentzIso` preserves `indefForm p q`. -/
theorem indefForm_indefLorentzIso {p q : ℕ} (e u : IndefSpace p q)
    (he : indefForm p q e e ≠ 0) (heu : indefForm p q e e = indefForm p q u u)
    (x y : IndefSpace p q) :
    indefForm p q (indefLorentzIso e u he heu x) (indefLorentzIso e u he heu y) =
      indefForm p q x y := by
  unfold indefLorentzIso
  split_ifs with h
  · exact indefForm_lorentzRefl h x y
  · change indefForm p q (-lorentzRefl (u + e) x) (-lorentzRefl (u + e) y) = _
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact indefForm_lorentzRefl (lorentzIso_plus_ne_zero he heu h) x y

/-- `indefLorentzIso e u` sends `e` to `u`. -/
@[simp] theorem indefLorentzIso_apply_base {p q : ℕ} (e u : IndefSpace p q)
    (he : indefForm p q e e ≠ 0) (heu : indefForm p q e e = indefForm p q u u) :
    indefLorentzIso e u he heu e = u := by
  have hsym := isSymm_indefForm p q
  unfold indefLorentzIso
  split_ifs with h
  · change lorentzRefl (u - e) e = u
    rw [lorentzRefl_apply]
    have hcoeff : 2 * indefForm p q e (u - e) / indefForm p q (u - e) (u - e) = -1 := by
      have hnum : 2 * indefForm p q e (u - e) = -indefForm p q (u - e) (u - e) := by
        simp only [map_sub, LinearMap.sub_apply, hsym.eq u e, heu]; ring
      rw [hnum, neg_div, div_self h]
    rw [hcoeff, neg_one_smul, sub_neg_eq_add, add_sub_cancel]
  · change -lorentzRefl (u + e) e = u
    rw [lorentzRefl_apply]
    have hplus := lorentzIso_plus_ne_zero he heu h
    have hcoeff : 2 * indefForm p q e (u + e) / indefForm p q (u + e) (u + e) = 1 := by
      have hnum : 2 * indefForm p q e (u + e) = indefForm p q (u + e) (u + e) := by
        simp only [map_add, LinearMap.add_apply, hsym.eq u e, heu]; ring
      rw [hnum, div_self hplus]
    rw [hcoeff, one_smul]; abel

/-- `indefLorentzIso` is an involution. -/
@[simp] theorem indefLorentzIso_symm_eq_self {p q : ℕ} (e u : IndefSpace p q)
    (he : indefForm p q e e ≠ 0) (heu : indefForm p q e e = indefForm p q u u) :
    (indefLorentzIso e u he heu).symm = indefLorentzIso e u he heu := by
  unfold indefLorentzIso; split_ifs <;> rfl

/-- The real ambient space $\mathbb{R}^{3, 19} = \Lambda_{\mathrm{K3}} \otimes \mathbb{R}$ of the
K3 lattice. -/
abbrev K3RealSpace := IndefSpace 3 19

/-- Twice the Bourbaki simple-root matrix embedding $E_8 \hookrightarrow \mathbb{R}^8$, satisfying
`e8DoubleMatrix * e8DoubleMatrixᵀ = 4 • CartanMatrix.E 8`. -/
private def e8DoubleMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 ∨ j.val = 7 then 1 else -1)
    else if i.val = 1 then (if j.val = 0 ∨ j.val = 1 then 2 else 0)
    else if j.val + 2 = i.val then -2
    else if j.val + 1 = i.val then 2
    else 0

private lemma e8DoubleMatrix_mul_transpose :
    e8DoubleMatrix * e8DoubleMatrixᵀ = 4 • CartanMatrix.E 8 := by decide

private noncomputable def e8RealEmbed : (Fin 8 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun x := WithLp.toLp 2 fun j ↦ (∑ i, x i * (e8DoubleMatrix i j : ℝ)) / 2
  map_add' x y := by
    ext j; simp only [PiLp.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' c x := by
    ext j; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]

private lemma inner_e8RealEmbed (x y : Fin 8 → ℝ) :
    inner ℝ (e8RealEmbed x) (e8RealEmbed y) =
      ∑ i, ∑ k, x i * ((CartanMatrix.E 8 i k : ℤ) : ℝ) * y k := by
  have hM : ∀ i k : Fin 8,
      ∑ j : Fin 8, (e8DoubleMatrix i j : ℝ) * (e8DoubleMatrix k j : ℝ) =
        4 * ((CartanMatrix.E 8 i k : ℤ) : ℝ) := fun i k ↦ by
    have hZ : (e8DoubleMatrix * e8DoubleMatrixᵀ) i k = (4 • CartanMatrix.E 8) i k :=
      congrArg (fun A : Matrix (Fin 8) (Fin 8) ℤ ↦ A i k) e8DoubleMatrix_mul_transpose
    have hR : (((e8DoubleMatrix * e8DoubleMatrixᵀ) i k : ℤ) : ℝ) =
        (((4 • CartanMatrix.E 8) i k : ℤ) : ℝ) := by exact_mod_cast hZ
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hR
  rw [PiLp.inner_apply]
  simp only [e8RealEmbed, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, RCLike.inner_apply,
    conj_trivial]
  calc ∑ j : Fin 8, ((∑ k, y k * (e8DoubleMatrix k j : ℝ)) / 2) *
          ((∑ i, x i * (e8DoubleMatrix i j : ℝ)) / 2)
      = (1 / 4 : ℝ) * ∑ j : Fin 8, ∑ i : Fin 8, ∑ k : Fin 8,
          (x i * y k) * ((e8DoubleMatrix i j : ℝ) * (e8DoubleMatrix k j : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, div_mul_div_comm, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 / 4 : ℝ) * ∑ i : Fin 8, ∑ k : Fin 8,
          (x i * y k) * ∑ j : Fin 8, (e8DoubleMatrix i j : ℝ) * (e8DoubleMatrix k j : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ = ∑ i, ∑ k, x i * ((CartanMatrix.E 8 i k : ℤ) : ℝ) * y k := by
        simp_rw [hM]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma e8RealEmbed_injective : Function.Injective e8RealEmbed := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hnorm : ∀ y : Fin 8 → ℝ, ∑ i, ∑ k, x i * ((CartanMatrix.E 8 i k : ℤ) : ℝ) * y k = 0 :=
    fun y ↦ by rw [← inner_e8RealEmbed, hx, inner_zero_left]
  have hcol : ∀ k, ∑ i, ((CartanMatrix.E 8 k i : ℤ) : ℝ) * x i = 0 := fun k ↦ by
    have hk := hnorm (Pi.single k 1)
    have hsym := CartanMatrix.E_isSymm 8
    have : ∑ i, x i * ((CartanMatrix.E 8 i k : ℤ) : ℝ) = 0 := by
      simpa [Pi.single_apply] using hk
    simpa [mul_comm, Matrix.IsSymm.apply hsym] using this
  have hmul : (CartanMatrix.E 8).map (Int.cast : ℤ → ℝ) *ᵥ x = 0 := by
    ext k; simpa [Matrix.mulVec, dotProduct] using hcol k
  have hdet : ((CartanMatrix.E 8).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix (CartanMatrix.E 8)).det ≠ 0
    rw [← RingHom.map_det (Int.castRingHom ℝ), CartanMatrix.E₈_det]; norm_num
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul

private lemma negativeE8_integralForm_cast (u w : negativeTypeE₈RootLattice) :
    (negativeTypeE₈RootLattice.integralForm u w : ℝ) =
      -inner ℝ (e8RealEmbed fun i ↦ (u.1 i : ℝ)) (e8RealEmbed fun i ↦ (w.1 i : ℝ)) := by
  have hu := (IntegralLattice.mem_typeE₈RootLattice_carrier_iff u.1).mp u.2
  have hw := (IntegralLattice.mem_typeE₈RootLattice_carrier_iff w.1).mp w.2
  choose uz huz using hu
  choose wz hwz using hw
  have hu' : u.1 = fun i ↦ (uz i : ℚ) := funext fun i ↦ (huz i).symm
  have hw' : w.1 = fun i ↦ (wz i : ℚ) := funext fun i ↦ (hwz i).symm
  have hrat : (negativeTypeE₈RootLattice.integralForm u w : ℚ) =
      -(((uz ᵥ* CartanMatrix.E 8) ⬝ᵥ wz : ℤ) : ℚ) := by
    rw [IntegralLattice.integralForm_cast, negativeTypeE₈RootLattice_form, LinearMap.neg_apply,
      LinearMap.neg_apply, hu', hw', IntegralLattice.form_typeE₈RootLattice_intCast]
  have hreal : (negativeTypeE₈RootLattice.integralForm u w : ℝ) =
      -(((uz ᵥ* CartanMatrix.E 8) ⬝ᵥ wz : ℤ) : ℝ) := by exact_mod_cast hrat
  rw [hreal, inner_e8RealEmbed]
  simp only [hu', hw', Rat.cast_intCast, Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma hyperbolicPlane_integralForm_cast (u w : IntegralLattice.hyperbolicPlane) :
    (IntegralLattice.hyperbolicPlane.integralForm u w : ℝ) =
      ((u.1 0 : ℝ) + (u.1 1 : ℝ)) / Real.sqrt 2 * (((w.1 0 : ℝ) + (w.1 1 : ℝ)) / Real.sqrt 2) -
      ((u.1 0 : ℝ) - (u.1 1 : ℝ)) / Real.sqrt 2 * (((w.1 0 : ℝ) - (w.1 1 : ℝ)) / Real.sqrt 2) := by
  have hrat : (IntegralLattice.hyperbolicPlane.integralForm u w : ℚ) =
      u.1 0 * w.1 1 + u.1 1 * w.1 0 := by
    rw [IntegralLattice.integralForm_cast, IntegralLattice.hyperbolicPlane_form_apply]
  have hreal : (IntegralLattice.hyperbolicPlane.integralForm u w : ℝ) =
      (u.1 0 : ℝ) * (w.1 1 : ℝ) + (u.1 1 : ℝ) * (w.1 0 : ℝ) := by exact_mod_cast hrat
  rw [hreal]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; rw [hsq]; ring

private noncomputable def k3RealEmbedPos (x : k3Lattice) : EuclideanSpace ℝ (Fin 3) :=
  let b := k3BlockEquiv x
  WithLp.toLp 2 ![
    ((b.1.1.1 0 : ℝ) + (b.1.1.1 1 : ℝ)) / Real.sqrt 2,
    ((b.1.2.1.1 0 : ℝ) + (b.1.2.1.1 1 : ℝ)) / Real.sqrt 2,
    ((b.1.2.2.1 0 : ℝ) + (b.1.2.2.1 1 : ℝ)) / Real.sqrt 2]

private noncomputable def k3RealEmbedNeg (x : k3Lattice) : EuclideanSpace ℝ (Fin 19) :=
  let b := k3BlockEquiv x
  let e₁ := e8RealEmbed fun i ↦ (b.2.1.1 i : ℝ)
  let e₂ := e8RealEmbed fun i ↦ (b.2.2.1 i : ℝ)
  WithLp.toLp 2 fun j : Fin 19 ↦
    if h0 : j.val = 0 then ((b.1.1.1 0 : ℝ) - (b.1.1.1 1 : ℝ)) / Real.sqrt 2
    else if h1 : j.val = 1 then ((b.1.2.1.1 0 : ℝ) - (b.1.2.1.1 1 : ℝ)) / Real.sqrt 2
    else if h2 : j.val = 2 then ((b.1.2.2.1 0 : ℝ) - (b.1.2.2.1 1 : ℝ)) / Real.sqrt 2
    else if h3 : j.val < 11 then e₁ ⟨j.val - 3, by omega⟩
    else e₂ ⟨j.val - 11, by omega⟩

/-- The canonical isometric discrete `ℤ`-linear embedding
`k3RealEmbed : k3Lattice →ₗ[ℤ] K3RealSpace` into `IndefSpace 3 19`. -/
noncomputable def k3RealEmbed : k3Lattice →ₗ[ℤ] K3RealSpace where
  toFun x := (k3RealEmbedPos x, k3RealEmbedNeg x)
  map_add' x y := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [k3RealEmbedPos] <;> ring
    · ext j
      simp only [k3RealEmbedNeg, Prod.snd_add, PiLp.add_apply, map_add, Prod.fst_add]
      split_ifs
      · simp; ring
      · simp; ring
      · simp; ring
      · have h : (fun i : Fin 8 ↦ ((k3BlockEquiv x).2.1.1 i : ℝ) +
            ((k3BlockEquiv y).2.1.1 i : ℝ)) =
            (fun i ↦ ((k3BlockEquiv x).2.1.1 i : ℝ)) +
            (fun i ↦ ((k3BlockEquiv y).2.1.1 i : ℝ)) := rfl
        simp only [Submodule.coe_add, Pi.add_apply, Rat.cast_add, h, map_add, PiLp.add_apply]
      · have h : (fun i : Fin 8 ↦ ((k3BlockEquiv x).2.2.1 i : ℝ) +
            ((k3BlockEquiv y).2.2.1 i : ℝ)) =
            (fun i ↦ ((k3BlockEquiv x).2.2.1 i : ℝ)) +
            (fun i ↦ ((k3BlockEquiv y).2.2.1 i : ℝ)) := rfl
        simp only [Submodule.coe_add, Pi.add_apply, Rat.cast_add, h, map_add, PiLp.add_apply]
  map_smul' c x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [k3RealEmbedPos, zsmul_eq_mul] <;> ring
    · ext j
      simp only [k3RealEmbedNeg, RingHom.id_apply, Prod.smul_snd, PiLp.smul_apply, map_zsmul,
        Prod.smul_fst, zsmul_eq_mul]
      split_ifs
      · simp; ring
      · simp; ring
      · simp; ring
      · have h : (fun i : Fin 8 ↦ (c : ℝ) * ((k3BlockEquiv x).2.1.1 i : ℝ)) =
            (c : ℝ) • (fun i ↦ ((k3BlockEquiv x).2.1.1 i : ℝ)) := rfl
        simp only [AddSubgroupClass.coe_zsmul, Pi.smul_apply, zsmul_eq_mul, Rat.cast_mul,
          Rat.cast_intCast, h, map_smul, PiLp.smul_apply, smul_eq_mul]
      · have h : (fun i : Fin 8 ↦ (c : ℝ) * ((k3BlockEquiv x).2.2.1 i : ℝ)) =
            (c : ℝ) • (fun i ↦ ((k3BlockEquiv x).2.2.1 i : ℝ)) := rfl
        simp only [AddSubgroupClass.coe_zsmul, Pi.smul_apply, zsmul_eq_mul, Rat.cast_mul,
          Rat.cast_intCast, h, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- **Isometry of the real K3 lattice embedding.** For all `x, y : k3Lattice`,
`indefForm 3 19 (k3RealEmbed x) (k3RealEmbed y) = (k3Lattice.integralForm x y : ℝ)`. -/
@[grind =] theorem indefForm_k3RealEmbed (x y : k3Lattice) :
    indefForm 3 19 (k3RealEmbed x) (k3RealEmbed y) = (k3Lattice.integralForm x y : ℝ) := by
  rw [integralForm_k3Lattice_block_eq]
  push_cast
  rw [hyperbolicPlane_integralForm_cast, hyperbolicPlane_integralForm_cast,
    hyperbolicPlane_integralForm_cast, negativeE8_integralForm_cast, negativeE8_integralForm_cast]
  rw [indefForm_apply]
  change inner ℝ (k3RealEmbedPos x) (k3RealEmbedPos y) -
    inner ℝ (k3RealEmbedNeg x) (k3RealEmbedNeg y) = _
  have hpos : inner ℝ (k3RealEmbedPos x) (k3RealEmbedPos y) =
      (((k3BlockEquiv x).1.1.1 0 : ℝ) + ((k3BlockEquiv x).1.1.1 1 : ℝ)) / Real.sqrt 2 *
        ((((k3BlockEquiv y).1.1.1 0 : ℝ) + ((k3BlockEquiv y).1.1.1 1 : ℝ)) / Real.sqrt 2) +
      (((k3BlockEquiv x).1.2.1.1 0 : ℝ) + ((k3BlockEquiv x).1.2.1.1 1 : ℝ)) / Real.sqrt 2 *
        ((((k3BlockEquiv y).1.2.1.1 0 : ℝ) + ((k3BlockEquiv y).1.2.1.1 1 : ℝ)) / Real.sqrt 2) +
      (((k3BlockEquiv x).1.2.2.1 0 : ℝ) + ((k3BlockEquiv x).1.2.2.1 1 : ℝ)) / Real.sqrt 2 *
        ((((k3BlockEquiv y).1.2.2.1 0 : ℝ) + ((k3BlockEquiv y).1.2.2.1 1 : ℝ)) / Real.sqrt 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [k3RealEmbedPos, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hneg : inner ℝ (k3RealEmbedNeg x) (k3RealEmbedNeg y) =
      (((k3BlockEquiv x).1.1.1 0 : ℝ) - ((k3BlockEquiv x).1.1.1 1 : ℝ)) / Real.sqrt 2 *
        ((((k3BlockEquiv y).1.1.1 0 : ℝ) - ((k3BlockEquiv y).1.1.1 1 : ℝ)) / Real.sqrt 2) +
      (((k3BlockEquiv x).1.2.1.1 0 : ℝ) - ((k3BlockEquiv x).1.2.1.1 1 : ℝ)) / Real.sqrt 2 *
        ((((k3BlockEquiv y).1.2.1.1 0 : ℝ) - ((k3BlockEquiv y).1.2.1.1 1 : ℝ)) / Real.sqrt 2) +
      (((k3BlockEquiv x).1.2.2.1 0 : ℝ) - ((k3BlockEquiv x).1.2.2.1 1 : ℝ)) / Real.sqrt 2 *
        ((((k3BlockEquiv y).1.2.2.1 0 : ℝ) - ((k3BlockEquiv y).1.2.2.1 1 : ℝ)) / Real.sqrt 2) +
      inner ℝ (e8RealEmbed fun i ↦ ((k3BlockEquiv x).2.1.1 i : ℝ))
        (e8RealEmbed fun i ↦ ((k3BlockEquiv y).2.1.1 i : ℝ)) +
      inner ℝ (e8RealEmbed fun i ↦ ((k3BlockEquiv x).2.2.1 i : ℝ))
        (e8RealEmbed fun i ↦ ((k3BlockEquiv y).2.2.1 i : ℝ)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
      k3RealEmbedNeg, PiLp.toLp_apply, ↓reduceDIte]
    norm_num; ring
  rw [hpos, hneg]; ring

/-- The real K3 lattice embedding `k3RealEmbed` is injective. -/
theorem k3RealEmbed_injective : Function.Injective k3RealEmbed := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hp : k3RealEmbedPos x = 0 := congrArg Prod.fst hx
  have hn : k3RealEmbedNeg x = 0 := congrArg Prod.snd hx
  have hH (u : IntegralLattice.hyperbolicPlane)
      (h1 : ((u.1 0 : ℝ) + (u.1 1 : ℝ)) / Real.sqrt 2 = 0)
      (h2 : ((u.1 0 : ℝ) - (u.1 1 : ℝ)) / Real.sqrt 2 = 0) : u = 0 := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have s1 : (u.1 0 : ℝ) + (u.1 1 : ℝ) = 0 := (div_eq_zero_iff.mp h1).resolve_right hne
    have s2 : (u.1 0 : ℝ) - (u.1 1 : ℝ) = 0 := (div_eq_zero_iff.mp h2).resolve_right hne
    ext i; fin_cases i
    · have : (u.1 0 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (u.1 1 : ℝ) = 0 := by linarith
      exact_mod_cast this
  have hE (u : negativeTypeE₈RootLattice)
      (he : e8RealEmbed (fun i ↦ (u.1 i : ℝ)) = 0) : u = 0 := by
    have h0 : (fun i ↦ (u.1 i : ℝ)) = 0 := e8RealEmbed_injective (he.trans (map_zero _).symm)
    ext i; have : (u.1 i : ℝ) = 0 := congrFun h0 i; exact_mod_cast this
  apply k3BlockEquiv.injective
  rw [map_zero]
  refine Prod.ext (Prod.ext (hH _ ?_ ?_) (Prod.ext (hH _ ?_ ?_) (hH _ ?_ ?_)))
    (Prod.ext (hE _ ?_) (hE _ ?_))
  · simpa [k3RealEmbedPos] using congrFun (congrArg WithLp.ofLp hp) 0
  · simpa [k3RealEmbedNeg] using congrFun (congrArg WithLp.ofLp hn) 0
  · simpa [k3RealEmbedPos] using congrFun (congrArg WithLp.ofLp hp) 1
  · simpa [k3RealEmbedNeg] using congrFun (congrArg WithLp.ofLp hn) 1
  · simpa [k3RealEmbedPos] using congrFun (congrArg WithLp.ofLp hp) 2
  · simpa [k3RealEmbedNeg] using congrFun (congrArg WithLp.ofLp hn) 2
  · ext k
    have h := congrFun (congrArg WithLp.ofLp hn) ⟨k.val + 3, by omega⟩
    have h1 : ¬ (k.val + 3 = 1) := by omega
    have h2 : ¬ (k.val + 3 = 2) := by omega
    have h3 : k.val + 3 < 11 := by omega
    simpa [k3RealEmbedNeg, h1, h2, h3] using h
  · ext k
    have h := congrFun (congrArg WithLp.ofLp hn) ⟨k.val + 11, by omega⟩
    have h1 : ¬ (k.val + 11 = 1) := by omega
    have h2 : ¬ (k.val + 11 = 2) := by omega
    have h3 : ¬ (k.val + 11 < 11) := by omega
    simpa [k3RealEmbedNeg, h1, h2, h3] using h

/-- **Discreteness of the K3 lattice in `K3RealSpace`.** For every radius `R : ℝ`, only finitely
many lattice vectors `x : k3Lattice` satisfy `‖k3RealEmbed x‖ ≤ R`. -/
theorem finite_k3RealEmbed_norm_le (R : ℝ) : {x : k3Lattice | ‖k3RealEmbed x‖ ≤ R}.Finite := by
  have he8Surj : Function.Surjective e8RealEmbed := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj e8RealEmbed_injective, Module.finrank_pi,
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let he8Equiv : (Fin 8 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    (LinearEquiv.ofBijective e8RealEmbed ⟨e8RealEmbed_injective, he8Surj⟩).toContinuousLinearEquiv
  let C : ℝ := ‖(he8Equiv.symm : EuclideanSpace ℝ (Fin 8) →L[ℝ] (Fin 8 → ℝ))‖
  let B : ℤ := ⌈max (Real.sqrt 2 * max R 0) (C * max R 0)⌉ + 1
  let box : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (-B) B) ×ˢ (Set.pi Set.univ fun _ ↦ Set.Icc (-B) B) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.Icc (-B) B) ×ˢ (Set.pi Set.univ fun _ ↦ Set.Icc (-B) B) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.Icc (-B) B)
  have hbox_fin : box.Finite :=
    (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod <|
      (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod <|
        (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod <|
          (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod
            (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _)
  let coords : k3Lattice → (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) :=
    fun x ↦
      let b := k3BlockEquiv x
      (fun i ↦ ((IntegralLattice.mem_hyperbolicPlane_carrier_iff b.1.1.1).mp b.1.1.2 i).choose,
       fun i ↦ ((IntegralLattice.mem_hyperbolicPlane_carrier_iff b.1.2.1.1).mp b.1.2.1.2 i).choose,
       fun i ↦ ((IntegralLattice.mem_hyperbolicPlane_carrier_iff b.1.2.2.1).mp b.1.2.2.2 i).choose,
       fun i ↦ ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff b.2.1.1).mp b.2.1.2 i).choose,
       fun i ↦ ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff b.2.2.1).mp b.2.2.2 i).choose)
  have hcoords_inj : Function.Injective coords := fun x y hxy ↦ by
    apply k3BlockEquiv.injective
    have hspecH (u v : IntegralLattice.hyperbolicPlane)
        (h : (fun i ↦ ((IntegralLattice.mem_hyperbolicPlane_carrier_iff u.1).mp u.2 i).choose) =
             (fun i ↦ ((IntegralLattice.mem_hyperbolicPlane_carrier_iff v.1).mp v.2 i).choose)) :
        u = v := by
      ext i
      rw [← ((IntegralLattice.mem_hyperbolicPlane_carrier_iff u.1).mp u.2 i).choose_spec,
        ← ((IntegralLattice.mem_hyperbolicPlane_carrier_iff v.1).mp v.2 i).choose_spec,
        congrFun h i]
    have hspecE (u v : negativeTypeE₈RootLattice)
        (h : (fun i ↦ ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff u.1).mp u.2 i).choose) =
             (fun i ↦ ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff v.1).mp v.2 i).choose)) :
        u = v := by
      ext i
      rw [← ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff u.1).mp u.2 i).choose_spec,
        ← ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff v.1).mp v.2 i).choose_spec,
        congrFun h i]
    exact Prod.ext
      (Prod.ext (hspecH _ _ (congrArg Prod.fst hxy))
        (Prod.ext (hspecH _ _ (congrArg (fun t ↦ t.2.1) hxy))
          (hspecH _ _ (congrArg (fun t ↦ t.2.2.1) hxy))))
      (Prod.ext (hspecE _ _ (congrArg (fun t ↦ t.2.2.2.1) hxy))
        (hspecE _ _ (congrArg (fun t ↦ t.2.2.2.2) hxy)))
  refine (hbox_fin.preimage hcoords_inj.injOn).subset fun x hx ↦ ?_
  have hxR : ‖k3RealEmbed x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
  have hpos_le : ‖k3RealEmbedPos x‖ ≤ max R 0 := (norm_fst_le (k3RealEmbed x)).trans hxR
  have hneg_le : ‖k3RealEmbedNeg x‖ ≤ max R 0 := (norm_snd_le (k3RealEmbed x)).trans hxR
  have hB_ge : max (Real.sqrt 2 * max R 0) (C * max R 0) ≤ (B : ℝ) := by
    have h1 : max (Real.sqrt 2 * max R 0) (C * max R 0) ≤
        ⌈max (Real.sqrt 2 * max R 0) (C * max R 0)⌉ := Int.le_ceil _
    have h2 : (⌈max (Real.sqrt 2 * max R 0) (C * max R 0)⌉ : ℝ) ≤ (B : ℝ) := by simp [B]
    exact h1.trans h2
  have hboundH (u : IntegralLattice.hyperbolicPlane)
      (hp : |((u.1 0 : ℝ) + (u.1 1 : ℝ)) / Real.sqrt 2| ≤ max R 0)
      (hn : |((u.1 0 : ℝ) - (u.1 1 : ℝ)) / Real.sqrt 2| ≤ max R 0) :
      ∀ i : Fin 2, ((IntegralLattice.mem_hyperbolicPlane_carrier_iff u.1).mp u.2 i).choose ∈
        Set.Icc (-B) B := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hp' : |(u.1 0 : ℝ) + (u.1 1 : ℝ)| ≤ Real.sqrt 2 * max R 0 := by
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos] at hp; linarith
    have hn' : |(u.1 0 : ℝ) - (u.1 1 : ℝ)| ≤ Real.sqrt 2 * max R 0 := by
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos] at hn; linarith
    intro i
    have hspec : ((((IntegralLattice.mem_hyperbolicPlane_carrier_iff u.1).mp u.2 i).choose : ℤ) :
        ℝ) = (u.1 i : ℝ) := by
      exact_mod_cast ((IntegralLattice.mem_hyperbolicPlane_carrier_iff u.1).mp u.2 i).choose_spec
    have hB1 : Real.sqrt 2 * max R 0 ≤ (B : ℝ) := (le_max_left _ _).trans hB_ge
    have habs : |(u.1 i : ℝ)| ≤ (B : ℝ) := by
      fin_cases i
      · change |(u.1 0 : ℝ)| ≤ (B : ℝ)
        have h := abs_add_le ((u.1 0 : ℝ) + (u.1 1 : ℝ)) ((u.1 0 : ℝ) - (u.1 1 : ℝ))
        have heq : ((u.1 0 : ℝ) + (u.1 1 : ℝ)) + ((u.1 0 : ℝ) - (u.1 1 : ℝ)) = 2 * (u.1 0 : ℝ) :=
          by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; linarith
      · change |(u.1 1 : ℝ)| ≤ (B : ℝ)
        have h := abs_sub ((u.1 0 : ℝ) + (u.1 1 : ℝ)) ((u.1 0 : ℝ) - (u.1 1 : ℝ))
        have heq : ((u.1 0 : ℝ) + (u.1 1 : ℝ)) - ((u.1 0 : ℝ) - (u.1 1 : ℝ)) = 2 * (u.1 1 : ℝ) :=
          by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; linarith
    rw [← hspec, abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hboundE (u : negativeTypeE₈RootLattice)
      (hnorm : ‖e8RealEmbed fun i ↦ (u.1 i : ℝ)‖ ≤ max R 0) :
      ∀ i : Fin 8, ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff u.1).mp u.2 i).choose ∈
        Set.Icc (-B) B := by
    let v : Fin 8 → ℝ := fun i ↦ (u.1 i : ℝ)
    have hnorm' : ‖he8Equiv v‖ ≤ max R 0 := hnorm
    have hv : ‖v‖ ≤ C * max R 0 := by
      have heq : v = he8Equiv.symm (he8Equiv v) := (he8Equiv.symm_apply_apply v).symm
      rw [heq]
      exact (ContinuousLinearMap.le_opNorm
          (he8Equiv.symm : EuclideanSpace ℝ (Fin 8) →L[ℝ] (Fin 8 → ℝ)) _).trans
        (mul_le_mul_of_nonneg_left hnorm' (norm_nonneg
          (he8Equiv.symm : EuclideanSpace ℝ (Fin 8) →L[ℝ] (Fin 8 → ℝ))))
    intro i
    have hq := ((IntegralLattice.mem_typeE₈RootLattice_carrier_iff u.1).mp u.2 i).choose_spec
    have hspec : ((((IntegralLattice.mem_typeE₈RootLattice_carrier_iff u.1).mp u.2 i).choose : ℤ) :
        ℝ) = v i := by
      change _ = (u.1 i : ℝ); exact_mod_cast hq
    have habs : |v i| ≤ (B : ℝ) :=
      ((norm_le_pi_norm v i).trans hv).trans ((le_max_right _ _).trans hB_ge)
    rw [← hspec, abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hcoord_pos (i : Fin 3) : |k3RealEmbedPos x i| ≤ max R 0 :=
    (PiLp.norm_apply_le (k3RealEmbedPos x) i).trans hpos_le
  have hcoord_neg (j : Fin 19) : |k3RealEmbedNeg x j| ≤ max R 0 :=
    (PiLp.norm_apply_le (k3RealEmbedNeg x) j).trans hneg_le
  have hnormE_slice (w : EuclideanSpace ℝ (Fin 8)) (d : ℕ) (hd : d + 8 ≤ 19)
      (hslice : ∀ k : Fin 8, k3RealEmbedNeg x ⟨k.val + d, by omega⟩ = w k) :
      ‖w‖ ≤ max R 0 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (le_max_right R 0)]
    refine le_trans ?_ ((sq_le_sq₀ (norm_nonneg _) (le_max_right R 0)).mpr hneg_le)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 8, ‖w i‖ ^ 2
        = ∑ j ∈ Finset.image (fun k : Fin 8 ↦ (⟨k.val + d, by omega⟩ : Fin 19)) Finset.univ,
            ‖k3RealEmbedNeg x j‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by
            have h' := congrArg Fin.val h; dsimp at h'; omega))]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hslice k]
      _ ≤ ∑ j : Fin 19, ‖k3RealEmbedNeg x j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hnormE1 : ‖e8RealEmbed fun i ↦ ((k3BlockEquiv x).2.1.1 i : ℝ)‖ ≤ max R 0 :=
    hnormE_slice _ 3 (by omega) fun k ↦ by
      have h1 : ¬ (k.val + 3 = 1) := by omega
      have h2 : ¬ (k.val + 3 = 2) := by omega
      have h3 : k.val + 3 < 11 := by omega
      simp [k3RealEmbedNeg, h1, h2, h3]
  have hnormE2 : ‖e8RealEmbed fun i ↦ ((k3BlockEquiv x).2.2.1 i : ℝ)‖ ≤ max R 0 :=
    hnormE_slice _ 11 (by omega) fun k ↦ by
      have h1 : ¬ (k.val + 11 = 1) := by omega
      have h2 : ¬ (k.val + 11 = 2) := by omega
      have h3 : ¬ (k.val + 11 < 11) := by omega
      simp [k3RealEmbedNeg, h1, h2, h3]
  have hhn0 : |(((k3BlockEquiv x).1.1.1 0 : ℝ) - ((k3BlockEquiv x).1.1.1 1 : ℝ)) / Real.sqrt 2| ≤
      max R 0 := by simpa [k3RealEmbedNeg] using hcoord_neg 0
  have hhn1 : |(((k3BlockEquiv x).1.2.1.1 0 : ℝ) - ((k3BlockEquiv x).1.2.1.1 1 : ℝ)) /
      Real.sqrt 2| ≤ max R 0 := by simpa [k3RealEmbedNeg] using hcoord_neg 1
  have hhn2 : |(((k3BlockEquiv x).1.2.2.1 0 : ℝ) - ((k3BlockEquiv x).1.2.2.1 1 : ℝ)) /
      Real.sqrt 2| ≤ max R 0 := by simpa [k3RealEmbedNeg] using hcoord_neg 2
  refine ⟨fun i _ ↦ hboundH _ (by simpa [k3RealEmbedPos] using hcoord_pos 0) hhn0 i,
    fun i _ ↦ hboundH _ (by simpa [k3RealEmbedPos] using hcoord_pos 1) hhn1 i,
    fun i _ ↦ hboundH _ (by simpa [k3RealEmbedPos] using hcoord_pos 2) hhn2 i,
    fun i _ ↦ hboundE _ hnormE1 i,
    fun i _ ↦ hboundE _ hnormE2 i⟩

/-! ### 3. Positive cones, ball complements, half-cones, and homotopy types -/

/-- The **positive cone** $\mathbf{K} = \{v \in \mathbb{R}^{p, q} \mid Q(v) > 0\}$. -/
@[expose] def positiveCone (p q : ℕ) : Set (IndefSpace p q) := {v | 0 < indefForm p q v v}

/-- Definitional unfolding of `positiveCone`. -/
theorem positiveCone_def (p q : ℕ) :
    positiveCone p q = {v | 0 < indefForm p q v v} := rfl

@[simp, grind =] theorem mem_positiveCone_iff {p q : ℕ} {v : IndefSpace p q} :
    v ∈ positiveCone p q ↔ 0 < indefForm p q v v := Iff.rfl

/-- The positive cone `positiveCone p q` is open in `IndefSpace p q`. -/
theorem isOpen_positiveCone (p q : ℕ) : IsOpen (positiveCone p q) :=
  isOpen_lt continuous_const ((continuous_indefForm p q).comp (continuous_id.prodMk continuous_id))

/-- The **positive cone above threshold $R$**,
$\mathbf{K}_{> R} = \{v \in \mathbb{R}^{p, q} \mid Q(v) > R\}$. -/
@[expose] def positiveConeAbove (p q : ℕ) (R : ℝ) : Set (IndefSpace p q) :=
  {v | R < indefForm p q v v}

/-- Definitional unfolding of `positiveConeAbove`. -/
theorem positiveConeAbove_def (p q : ℕ) (R : ℝ) :
    positiveConeAbove p q R = {v | R < indefForm p q v v} := rfl

@[simp, grind =] theorem mem_positiveConeAbove_iff {p q : ℕ} {R : ℝ} {v : IndefSpace p q} :
    v ∈ positiveConeAbove p q R ↔ R < indefForm p q v v := Iff.rfl

/-- The thresholded positive cone `positiveConeAbove p q R` is open in `IndefSpace p q`. -/
theorem isOpen_positiveConeAbove (p q : ℕ) (R : ℝ) : IsOpen (positiveConeAbove p q R) :=
  isOpen_lt continuous_const ((continuous_indefForm p q).comp (continuous_id.prodMk continuous_id))

@[simp, grind =] theorem positiveConeAbove_zero (p q : ℕ) :
    positiveConeAbove p q 0 = positiveCone p q := rfl

/-- **Homotopy equivalence $\mathbf{K}_{> R} \simeq S^{p-1}$.** For every `R ≥ 0`, the positive
cone above threshold `R` in `IndefSpace p q` is homotopy equivalent to the unit sphere in
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def positiveConeAboveHomotopyEquivSphere (p q : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    positiveConeAbove p q R ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
  have hnorm_pos : ∀ v : positiveConeAbove p q R, 0 < ‖v.1.1‖ := fun v ↦ by
    have hv : R < ‖v.1.1‖ ^ 2 - ‖v.1.2‖ ^ 2 := by
      have h := v.2; rwa [mem_positiveConeAbove_iff, indefForm_self] at h
    have hsq : 0 < ‖v.1.1‖ ^ 2 := by nlinarith [sq_nonneg ‖v.1.2‖]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hR1 : 0 < Real.sqrt (R + 1) := by positivity
  have hto_mem : ∀ v : positiveConeAbove p q R,
      ‖v.1.1‖⁻¹ • v.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := fun v ↦ by
    rw [mem_sphere_zero_iff_norm, _root_.norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hnorm_pos v), inv_mul_cancel₀ (hnorm_pos v).ne']
  have hinv_mem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      ((Real.sqrt (R + 1) • u.1, 0) : IndefSpace p q) ∈ positiveConeAbove p q R := fun u ↦ by
    rw [mem_positiveConeAbove_iff, indefForm_self, _root_.norm_smul, Real.norm_eq_abs,
      abs_of_pos hR1, mem_sphere_zero_iff_norm.mp u.2, mul_one,
      Real.sq_sqrt (by linarith), norm_zero, zero_pow two_ne_zero, sub_zero]
    linarith
  let toFun : C(positiveConeAbove p q R, Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
    ⟨fun v ↦ ⟨‖v.1.1‖⁻¹ • v.1.1, hto_mem v⟩,
      Continuous.subtype_mk
        (((continuous_fst.comp continuous_subtype_val).norm.inv₀ fun v ↦ (hnorm_pos v).ne').smul
          (continuous_fst.comp continuous_subtype_val)) hto_mem⟩
  let invFun : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, positiveConeAbove p q R) :=
    ⟨fun u ↦ ⟨(Real.sqrt (R + 1) • u.1, 0), hinv_mem u⟩,
      Continuous.subtype_mk
        ((continuous_const.smul (f := fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
          Real.sqrt (R + 1)) continuous_subtype_val).prodMk continuous_const) hinv_mem⟩
  have hhom_mem : ∀ tv : I × positiveConeAbove p q R,
      ((((1 - (tv.1 : ℝ)) * Real.sqrt (R + 1) / ‖tv.2.1.1‖ + (tv.1 : ℝ)) •
        tv.2.1.1, (tv.1 : ℝ) • tv.2.1.2) : IndefSpace p q) ∈ positiveConeAbove p q R := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨v, hv⟩⟩
    have ha : 0 < ‖v.1‖ := hnorm_pos ⟨v, hv⟩
    rw [mem_positiveConeAbove_iff, indefForm_self] at hv ⊢
    have hc : 0 ≤ (1 - t) * Real.sqrt (R + 1) / ‖v.1‖ + t := by positivity
    change R < ‖((1 - t) * Real.sqrt (R + 1) / ‖v.1‖ + t) • v.1‖ ^ 2 - ‖t • v.2‖ ^ 2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hc, abs_of_nonneg ht0]
    have h1 : ((1 - t) * Real.sqrt (R + 1) / ‖v.1‖ + t) * ‖v.1‖ =
        (1 - t) * Real.sqrt (R + 1) + t * ‖v.1‖ := by field_simp [ha.ne']
    rw [h1]
    have hr2 : Real.sqrt (R + 1) ^ 2 = R + 1 := Real.sq_sqrt (by linarith)
    have hra : R ≤ Real.sqrt (R + 1) * ‖v.1‖ := by
      have hsq : R ^ 2 ≤ (Real.sqrt (R + 1) * ‖v.1‖) ^ 2 := by
        rw [mul_pow, hr2]; nlinarith [sq_nonneg ‖v.2‖]
      nlinarith [mul_nonneg hR1.le ha.le]
    have hdecomp : ((1 - t) * Real.sqrt (R + 1) + t * ‖v.1‖) ^ 2 - (t * ‖v.2‖) ^ 2 - R =
        (1 - t) ^ 2 * (Real.sqrt (R + 1) ^ 2 - R) +
        2 * t * (1 - t) * (Real.sqrt (R + 1) * ‖v.1‖ - R) +
        t ^ 2 * (‖v.1‖ ^ 2 - ‖v.2‖ ^ 2 - R) := by ring
    have hterm2 : 0 ≤ 2 * t * (1 - t) * (Real.sqrt (R + 1) * ‖v.1‖ - R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.mpr ht1))
        (sub_nonneg.mpr hra)
    have hpos_sum : 0 < (1 - t) ^ 2 * (Real.sqrt (R + 1) ^ 2 - R) +
        t ^ 2 * (‖v.1‖ ^ 2 - ‖v.2‖ ^ 2 - R) := by
      by_cases ht : t = 0
      · subst ht; rw [hr2]; nlinarith
      · have ht_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        have h1_nn : 0 ≤ (1 - t) ^ 2 * (Real.sqrt (R + 1) ^ 2 - R) :=
          mul_nonneg (sq_nonneg _) (by rw [hr2]; linarith)
        have h3_pos : 0 < t ^ 2 * (‖v.1‖ ^ 2 - ‖v.2‖ ^ 2 - R) :=
          mul_pos ht_pos (by linarith)
        linarith
    linarith
  refine ⟨toFun, invFun, ?_, ?_⟩
  · refine ⟨⟨⟨fun tv ↦ ⟨(((1 - (tv.1 : ℝ)) * Real.sqrt (R + 1) / ‖tv.2.1.1‖ + (tv.1 : ℝ)) •
            tv.2.1.1, (tv.1 : ℝ) • tv.2.1.2), hhom_mem tv⟩, ?_⟩, ?_, ?_⟩⟩
    · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) hhom_mem
      · have hcont_t : Continuous fun tv : I × positiveConeAbove p q R ↦ (tv.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have hcont_v1 : Continuous fun tv : I × positiveConeAbove p q R ↦ tv.2.1.1 :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
        refine (((continuous_const.sub hcont_t).mul continuous_const).div hcont_v1.norm
          (fun tv ↦ (hnorm_pos tv.2).ne')).add hcont_t |>.smul hcont_v1
      · exact (continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    · intro v; apply Subtype.ext; apply Prod.ext
      · simp [toFun, invFun, smul_smul, div_eq_mul_inv]
      · simp [invFun]
    · intro v; apply Subtype.ext; apply Prod.ext <;> simp
  · have hcomp : toFun.comp invFun = ContinuousMap.id _ := by
      ext u; simp [toFun, invFun, norm_smul, abs_of_pos hR1, mem_sphere_zero_iff_norm.mp u.2,
        smul_smul, inv_mul_cancel₀ hR1.ne']
    rw [hcomp]

/-- The **positive half-cone**
$\mathbf{K}^+_\omega = \{v \in \mathbf{K} \mid B(v, \omega) > 0\}$. -/
@[expose] def positiveConePos (p q : ℕ) (ω : IndefSpace p q) : Set (IndefSpace p q) :=
  {v ∈ positiveCone p q | 0 < indefForm p q v ω}

/-- Definitional unfolding of `positiveConePos`. -/
theorem positiveConePos_def (p q : ℕ) (ω : IndefSpace p q) :
    positiveConePos p q ω = {v ∈ positiveCone p q | 0 < indefForm p q v ω} := rfl

@[simp, grind =] theorem mem_positiveConePos_iff {p q : ℕ} {ω v : IndefSpace p q} :
    v ∈ positiveConePos p q ω ↔ v ∈ positiveCone p q ∧ 0 < indefForm p q v ω := Iff.rfl

/-- The **negative half-cone**
$\mathbf{K}^-_\omega = \{v \in \mathbf{K} \mid B(v, \omega) < 0\}$. -/
@[expose] def positiveConeNeg (p q : ℕ) (ω : IndefSpace p q) : Set (IndefSpace p q) :=
  {v ∈ positiveCone p q | indefForm p q v ω < 0}

/-- Definitional unfolding of `positiveConeNeg`. -/
theorem positiveConeNeg_def (p q : ℕ) (ω : IndefSpace p q) :
    positiveConeNeg p q ω = {v ∈ positiveCone p q | indefForm p q v ω < 0} := rfl

@[simp, grind =] theorem mem_positiveConeNeg_iff {p q : ℕ} {ω v : IndefSpace p q} :
    v ∈ positiveConeNeg p q ω ↔ v ∈ positiveCone p q ∧ indefForm p q v ω < 0 := Iff.rfl

/-- The **thresholded negative half-cone**
$\mathbf{K}^-_{\omega, > R} = \{v \in \mathbf{K}_{> R} \mid B(v, \omega) < 0\}$. -/
@[expose] def positiveConeNegAbove (p q : ℕ) (ω : IndefSpace p q) (R : ℝ) : Set (IndefSpace p q) :=
  {v ∈ positiveConeAbove p q R | indefForm p q v ω < 0}

/-- Definitional unfolding of `positiveConeNegAbove`. -/
theorem positiveConeNegAbove_def (p q : ℕ) (ω : IndefSpace p q) (R : ℝ) :
    positiveConeNegAbove p q ω R = {v ∈ positiveConeAbove p q R | indefForm p q v ω < 0} := rfl

@[simp, grind =] theorem mem_positiveConeNegAbove_iff {p q : ℕ} {ω v : IndefSpace p q} {R : ℝ} :
    v ∈ positiveConeNegAbove p q ω R ↔ v ∈ positiveConeAbove p q R ∧ indefForm p q v ω < 0 :=
  Iff.rfl

@[simp, grind =] theorem positiveConeNegAbove_zero (p q : ℕ) (ω : IndefSpace p q) :
    positiveConeNegAbove p q ω 0 = positiveConeNeg p q ω := rfl

/-- **Contractibility of $\mathbf{K}^-_{\omega, > R}$.** For `ω ∈ positiveCone p q` and `R ≥ 0`,
`positiveConeNegAbove p q ω R` is contractible via a two-segment linear homotopy to `-c • ω`. -/
theorem contractibleSpace_positiveConeNegAbove {p q : ℕ} {ω : IndefSpace p q}
    (hω : ω ∈ positiveCone p q) {R : ℝ} (hR : 0 ≤ R) :
    ContractibleSpace (positiveConeNegAbove p q ω R) := by
  have hq : 0 < indefForm p q ω ω := hω
  have hsym := isSymm_indefForm p q
  let c : ℝ := Real.sqrt ((R + 1) / indefForm p q ω ω)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) hq)
  have hc_sq : c ^ 2 * indefForm p q ω ω = R + 1 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hq.le), div_mul_cancel₀ _ hq.ne']
  have hmem_base : -(c • ω) ∈ positiveConeNegAbove p q ω R := by
    refine ⟨?_, ?_⟩
    · rw [mem_positiveConeAbove_iff, map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_smul,
        map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hc_sq]
      linarith
    · simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
  let base : positiveConeNegAbove p q ω R := ⟨-(c • ω), hmem_base⟩
  have hseg1 : ∀ (t : I) (v : positiveConeNegAbove p q ω R),
      v.1 - (t : ℝ) • (c • ω) ∈ positiveConeNegAbove p q ω R := by
    rintro ⟨t, ht0, _⟩ ⟨v, hvR, hvω⟩
    refine ⟨?_, ?_⟩
    · rw [mem_positiveConeAbove_iff] at hvR ⊢
      have hexp : indefForm p q (v - t • (c • ω)) (v - t • (c • ω)) =
          indefForm p q v v - 2 * t * c * indefForm p q v ω +
            t ^ 2 * (c ^ 2 * indefForm p q ω ω) := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hsym.eq ω v]; ring
      rw [hexp, hc_sq]
      nlinarith [mul_nonneg ht0 hc_pos.le, sq_nonneg t]
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ht0 hc_pos.le]
  have hseg2 : ∀ (s : I) (v : positiveConeNegAbove p q ω R),
      (1 - (s : ℝ)) • v.1 - c • ω ∈ positiveConeNegAbove p q ω R := by
    rintro ⟨s, _, hs1⟩ ⟨v, hvR, hvω⟩
    have hs : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    refine ⟨?_, ?_⟩
    · rw [mem_positiveConeAbove_iff] at hvR ⊢
      have hexp : indefForm p q ((1 - s) • v - c • ω) ((1 - s) • v - c • ω) =
          (1 - s) ^ 2 * indefForm p q v v - 2 * (1 - s) * c * indefForm p q v ω +
            c ^ 2 * indefForm p q ω ω := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hsym.eq ω v]; ring
      rw [hexp, hc_sq]
      nlinarith [mul_nonneg hs hc_pos.le, sq_nonneg (1 - s)]
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
  let mid : C(positiveConeNegAbove p q ω R, positiveConeNegAbove p q ω R) :=
    ⟨fun v ↦ ⟨v.1 - c • ω, by simpa using hseg1 1 v⟩,
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const)
        (fun v ↦ by simpa using hseg1 1 v)⟩
  have h1 : (ContinuousMap.id _).Homotopic mid :=
    ⟨⟨⟨fun tv ↦ ⟨tv.2.1 - (tv.1 : ℝ) • (c • ω), hseg1 tv.1 tv.2⟩,
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_snd).sub
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        (fun tv ↦ hseg1 tv.1 tv.2)⟩,
      fun v ↦ Subtype.ext (by simp), fun v ↦ Subtype.ext (by simp [mid])⟩⟩
  have h2 : mid.Homotopic (ContinuousMap.const _ base) :=
    ⟨⟨⟨fun sv ↦ ⟨(1 - (sv.1 : ℝ)) • sv.2.1 - c • ω, hseg2 sv.1 sv.2⟩,
      Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
        (fun sv ↦ hseg2 sv.1 sv.2)⟩,
      fun v ↦ Subtype.ext (by simp [mid]), fun v ↦ Subtype.ext (by simp [base])⟩⟩
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨base, h1.trans h2⟩

/-- **Contractibility of the negative half-cone $\mathbf{K}^-_\omega$.** -/
theorem contractibleSpace_positiveConeNeg {p q : ℕ} {ω : IndefSpace p q}
    (hω : ω ∈ positiveCone p q) : ContractibleSpace (positiveConeNeg p q ω) :=
  contractibleSpace_positiveConeNegAbove hω le_rfl

/-- **Contractibility of the positive half-cone $\mathbf{K}^+_\omega$.** -/
theorem contractibleSpace_positiveConePos {p q : ℕ} {ω : IndefSpace p q}
    (hω : ω ∈ positiveCone p q) : ContractibleSpace (positiveConePos p q ω) := by
  have : ContractibleSpace (positiveConeNeg p q ω) := contractibleSpace_positiveConeNeg hω
  have hneg1 : ∀ v : positiveConePos p q ω, -v.1 ∈ positiveConeNeg p q ω := fun ⟨v, hv1, hv2⟩ ↦
    ⟨by simpa [mem_positiveCone_iff] using hv1, by simpa using hv2⟩
  have hneg2 : ∀ v : positiveConeNeg p q ω, -v.1 ∈ positiveConePos p q ω := fun ⟨v, hv1, hv2⟩ ↦
    ⟨by simpa [mem_positiveCone_iff] using hv1, by simpa using hv2⟩
  let e : positiveConePos p q ω ≃ₜ positiveConeNeg p q ω :=
    { toFun := fun v ↦ ⟨-v.1, hneg1 v⟩
      invFun := fun v ↦ ⟨-v.1, hneg2 v⟩
      left_inv := fun v ↦ Subtype.ext (neg_neg v.1)
      right_inv := fun v ↦ Subtype.ext (neg_neg v.1)
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val.neg hneg1
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val.neg hneg2 }
  exact e.contractibleSpace

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witnesses on `IndefSpace 3 19` -/

/-- Concrete `[Nontrivial]` positive and negative witnesses for `positiveCone`,
`positiveConeAbove`, `positiveConePos`, `positiveConeNeg`, `positiveConeNegAbove`, and
`indefLorentzIso` on `K3RealSpace = IndefSpace 3 19`. -/
theorem k3PeriodDomain_cone_nontrivial_witnesses :
    let e₀ : K3RealSpace := (EuclideanSpace.single 0 1, 0)
    let e₁ : K3RealSpace := (EuclideanSpace.single 1 1, 0)
    let f₀ : K3RealSpace := (0, EuclideanSpace.single 0 1)
    let h₀ : indefForm 3 19 e₀ e₀ ≠ 0 := by
      rw [indefForm_self]; norm_num [e₀]
    let h₀₁ : indefForm 3 19 e₀ e₀ = indefForm 3 19 e₁ e₁ := by
      rw [indefForm_self, indefForm_self]; simp [e₀, e₁]
    e₀ ∈ positiveCone 3 19 ∧ f₀ ∉ positiveCone 3 19 ∧
      (2 • e₀) ∈ positiveConeAbove 3 19 3 ∧ e₀ ∉ positiveConeAbove 3 19 3 ∧
      e₀ ∈ positiveConePos 3 19 e₀ ∧ (-e₀) ∉ positiveConePos 3 19 e₀ ∧
      (-e₀) ∈ positiveConeNeg 3 19 e₀ ∧ e₀ ∉ positiveConeNeg 3 19 e₀ ∧
      (-(2 • e₀)) ∈ positiveConeNegAbove 3 19 e₀ 3 ∧
      (-e₀) ∉ positiveConeNegAbove 3 19 e₀ 3 ∧
      indefLorentzIso e₀ e₁ h₀ h₀₁ e₀ = e₁ ∧ indefLorentzIso e₀ e₁ h₀ h₀₁ f₀ = f₀ := by
  intro e₀ e₁ f₀ h₀ h₀₁
  have he₀ : indefForm 3 19 e₀ e₀ = 1 := by rw [indefForm_self]; simp [e₀]
  have hf₀ : indefForm 3 19 f₀ f₀ = -1 := by rw [indefForm_self]; simp [f₀]
  have he₀2 : indefForm 3 19 (2 • e₀) (2 • e₀) = 4 := by
    rw [two_smul]; simp only [map_add, LinearMap.add_apply, he₀]; norm_num
  have he₀2_e₀ : indefForm 3 19 (-(2 • e₀)) e₀ = -2 := by
    rw [map_neg, LinearMap.neg_apply, two_smul, map_add, LinearMap.add_apply, he₀]; norm_num
  have hf₀_diff : indefForm 3 19 f₀ (e₁ - e₀) = 0 := by
    simp [f₀, e₀, e₁, indefForm_apply]
  refine ⟨by rw [mem_positiveCone_iff, he₀]; norm_num,
    by rw [mem_positiveCone_iff, hf₀]; norm_num,
    by rw [mem_positiveConeAbove_iff, he₀2]; norm_num,
    by rw [mem_positiveConeAbove_iff, he₀]; norm_num,
    ⟨by rw [mem_positiveCone_iff, he₀]; norm_num, by rw [he₀]; norm_num⟩,
    fun h ↦ by have := h.2; rw [map_neg, LinearMap.neg_apply, he₀] at this; norm_num at this,
    ⟨by rw [mem_positiveCone_iff, map_neg, map_neg, LinearMap.neg_apply, neg_neg, he₀]; norm_num,
      by rw [map_neg, LinearMap.neg_apply, he₀]; norm_num⟩,
    fun h ↦ by have := h.2; linarith [he₀],
    ⟨by rw [mem_positiveConeAbove_iff, map_neg, map_neg, LinearMap.neg_apply, neg_neg, he₀2]
        norm_num,
      by linarith [he₀2_e₀]⟩,
    fun h ↦ by
      have h1 := h.1
      rw [mem_positiveConeAbove_iff, map_neg, map_neg, LinearMap.neg_apply, neg_neg, he₀] at h1
      norm_num at h1,
    indefLorentzIso_apply_base e₀ e₁ h₀ h₀₁, ?_⟩
  rw [indefLorentzIso_def]
  split_ifs with hdiff
  · simp [hf₀_diff]
  · exfalso; apply hdiff
    simp only [map_sub, LinearMap.sub_apply, indefForm_apply, e₀, e₁]
    simp [PiLp.inner_apply]

end AlgebraicGeometry
