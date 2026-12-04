module

public import PaperLib.Topology.QuaternionicProjectiveSpace.TwistorFibration.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Basic

/-!
# Local Trivializations and Serre Fibration Property of the Twistor Projection

Over each standard affine open set $U_k = \{X_k \neq 0\} \subseteq \mathbb{HP}^n$, the normalized
$k$-th quaternionic coordinate $\lVert \Phi_n(z)_k \rVert^{-1} \Phi_n(z)_k \in S^3$ descends under
left $S^1$-multiplication to a continuous fiber coordinate into $\mathbb{CP}^1$, yielding explicit
local trivializations $T_k : \pi_{\mathrm{tw}}^{-1}(U_k) \simeq_t U_k \times \mathbb{CP}^1$ of the
Penrose–Calabi twistor projection `twistorProj n`. Consequently, `twistorProj n` is locally trivial
with fiber $\mathbb{CP}^1$ and is a Serre fibration for every $n \in \mathbb{N}$.

## Main declarations

- `TauCeti.QuaternionicProjectiveSpace.twistorTrivialization`: explicit local trivialization
  `Bundle.Trivialization (ComplexProjectiveSpace 1) (twistorProj n)` over `affineOpen k`.
- `TauCeti.QuaternionicProjectiveSpace.twistorTrivialization_baseSet`,
  `TauCeti.QuaternionicProjectiveSpace.twistorTrivialization_apply_mk`,
  `TauCeti.QuaternionicProjectiveSpace.twistorTrivialization_symm_apply_mk`: base-set and
  forward/inverse evaluation formulas on homogeneous representatives.
- `TauCeti.QuaternionicProjectiveSpace.exists_trivialization_twistorProj`: local triviality of
  `twistorProj n` over $\mathbb{HP}^n$ with fiber $\mathbb{CP}^1$.
- `TauCeti.QuaternionicProjectiveSpace.twistorProj_mem_serreFibrations`: Serre fibration property
  of `twistorProj n` for every $n \in \mathbb{N}$.
-/

public section

noncomputable section

open Metric MulOpposite Set
open scoped RightActions Quaternion

namespace TauCeti.QuaternionicProjectiveSpace

section LocalTrivializations

private def circleToUnitQuat (u : sphere (0 : ℂ) 1) : sphere (0 : ℍ) 1 :=
  ⟨(u : ℂ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖((u : ℂ) : ℍ)‖ ^ 2 = ‖(u : ℂ)‖ ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hu : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    nlinarith [norm_nonneg ((u : ℂ) : ℍ)]⟩

private lemma unitSphereIsometryEquiv_complexEven_smul (n : ℕ) (u : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv (u • z) =
      (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z <• circleToUnitQuat u := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, Sphere.coe_sphere_smul,
    Sphere.coe_op_sphere_smul, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, unop_op]
  exact complexEvenToQuaternionPiLp_smul n (u : ℂ) z.1

private lemma complexFin2SphereHomeomorphUnitQuat_smul (u : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    complexFin2SphereHomeomorphUnitQuat (u • w) =
      complexFin2SphereHomeomorphUnitQuat w * circleToUnitQuat u := by
  apply Subtype.ext
  rw [coe_complexFin2SphereHomeomorphUnitQuat_apply, Sphere.coe_sphere_smul,
    Metric.unitSphere.coe_mul, coe_complexFin2SphereHomeomorphUnitQuat_apply,
    ← complexFin2EquivQuaternion_apply, ← complexFin2EquivQuaternion_apply]
  exact complexFin2EquivQuaternion_smul (u : ℂ) w.1

private lemma sphereDirection_op_smul_coord {n : ℕ} (k : Fin (n + 1)) (q : sphere (0 : ℍ) 1)
    {v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hv : mk n v ∈ affineOpen k) :
    sphereDirection 1 ((v <• q).1 k) = sphereDirection 1 (v.1 k) * q := by
  have hv' : v.1 k ≠ 0 := (mk_mem_affineOpen_iff k v).1 hv
  have h : (v <• q).1 k =
      ‖v.1 k‖ • ((sphereDirection 1 (v.1 k) * q : sphere (0 : ℍ) 1) : ℍ) := by
    simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
      Metric.unitSphere.coe_mul, ← smul_mul_assoc, norm_smul_sphereDirection]
  rw [h, sphereDirection_smul_of_pos _ (norm_pos_iff.2 hv')]

private lemma twistorFiberCoord_smul {n : ℕ} (k : Fin (n + 1)) (u : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    ComplexProjectiveSpace.mk 1
        (complexFin2SphereHomeomorphUnitQuat.symm
          (sphereDirection 1 (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv (u • z) :
            PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k))) =
      ComplexProjectiveSpace.mk 1
        (complexFin2SphereHomeomorphUnitQuat.symm
          (sphereDirection 1 (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z :
            PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k))) := by
  set v := (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z
  by_cases hv : v.1 k = 0
  · have huv : ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv (u • z) :
        PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k = 0 := by
      rw [unitSphereIsometryEquiv_complexEven_smul, Sphere.coe_op_sphere_smul, PiLp.smul_apply,
        op_smul_eq_mul, hv, zero_mul]
    rw [huv, hv]
  · have hmem : mk n v ∈ affineOpen k := (mk_mem_affineOpen_iff k v).2 hv
    rw [unitSphereIsometryEquiv_complexEven_smul, sphereDirection_op_smul_coord k _ hmem]
    set q := sphereDirection 1 (v.1 k)
    have hsymm : complexFin2SphereHomeomorphUnitQuat.symm (q * circleToUnitQuat u) =
        u • complexFin2SphereHomeomorphUnitQuat.symm q := by
      apply complexFin2SphereHomeomorphUnitQuat.injective
      rw [Homeomorph.apply_symm_apply, complexFin2SphereHomeomorphUnitQuat_smul,
        Homeomorph.apply_symm_apply]
    rw [hsymm, ComplexProjectiveSpace.mk_smul]

private def twistorFiberCoord {n : ℕ} (k : Fin (n + 1)) :
    ComplexProjectiveSpace (2 * n + 1) → ComplexProjectiveSpace 1 :=
  ComplexProjectiveSpace.lift (2 * n + 1)
    (fun z ↦ ComplexProjectiveSpace.mk 1
      (complexFin2SphereHomeomorphUnitQuat.symm
        (sphereDirection 1 (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z :
          PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k))))
    (twistorFiberCoord_smul k)

private lemma twistorFiberCoord_mk {n : ℕ} (k : Fin (n + 1))
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    twistorFiberCoord k (ComplexProjectiveSpace.mk (2 * n + 1) z) =
      ComplexProjectiveSpace.mk 1
        (complexFin2SphereHomeomorphUnitQuat.symm
          (sphereDirection 1 (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z :
            PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k))) :=
  ComplexProjectiveSpace.lift_mk (2 * n + 1) _ _ z

private lemma continuousOn_twistorFiberCoord {n : ℕ} (k : Fin (n + 1)) :
    ContinuousOn (twistorFiberCoord k) (twistorProj n ⁻¹' affineOpen k) := by
  have hopen : IsOpen (twistorProj n ⁻¹' affineOpen k) :=
    (isOpen_affineOpen k).preimage (continuous_twistorProj n)
  have hq := (ComplexProjectiveSpace.isOpenQuotientMap_mk (2 * n + 1)).isQuotientMap
  rw [hq.continuousOn_isOpen_iff hopen]
  intro z hz
  have hv0 : (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z :
      PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k) ≠ 0 := by
    have hmem :
        mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) ∈ affineOpen k := by
      simpa only [mem_preimage, twistorProj_mk] using hz
    exact (mk_mem_affineOpen_iff k _).1 hmem
  have hcontAt : ContinuousAt
      (fun z' : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1 ↦
        ComplexProjectiveSpace.mk 1
          (complexFin2SphereHomeomorphUnitQuat.symm
            (sphereDirection 1 (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z' :
              PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k)))) z := by
    refine (ComplexProjectiveSpace.continuous_mk 1).continuousAt.comp ?_
    refine complexFin2SphereHomeomorphUnitQuat.symm.continuous.continuousAt.comp ?_
    exact (continuousAt_sphereDirection 1 hv0).comp
      (f := fun z' : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1 ↦
        (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z' :
          PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k))
      (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℍ) k).comp
        (continuous_subtype_val.comp
          (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.continuous)).continuousAt)
  exact (hcontAt.congr
    (Filter.Eventually.of_forall fun z' ↦ (twistorFiberCoord_mk k z').symm)).continuousWithinAt

private def quatCanonicalSection {n : ℕ} (k : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) :
    sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
  (hopfTrivialization k).toOpenPartialHomeomorph.symm (p, 1)

private lemma quatCanonicalSection_mk {n : ℕ} (k : Fin (n + 1))
    {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hx : mk n x ∈ affineOpen k) :
    quatCanonicalSection k (mk n x) = x <• (sphereDirection 1 (x.1 k))⁻¹ := by
  dsimp [quatCanonicalSection]
  rw [hopfTrivialization_symm_apply_mk hx 1, mul_one]
  rfl

private lemma continuousOn_quatCanonicalSection {n : ℕ} (k : Fin (n + 1)) :
    ContinuousOn (quatCanonicalSection k) (affineOpen k) := by
  refine (hopfTrivialization k).toOpenPartialHomeomorph.continuousOn_invFun.comp
    (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ?_
  rw [Bundle.Trivialization.mem_target, hopfTrivialization_baseSet]
  exact hp

private def twistorTrivInv {n : ℕ} (k : Fin (n + 1))
    (pw : QuaternionicProjectiveSpace n × ComplexProjectiveSpace 1) :
    ComplexProjectiveSpace (2 * n + 1) :=
  (twistorFiberHomeomorph (quatCanonicalSection k pw.1) pw.2 :
    ComplexProjectiveSpace (2 * n + 1))

private lemma twistorTrivInv_mk {n : ℕ} (k : Fin (n + 1))
    {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hx : mk n x ∈ affineOpen k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    twistorTrivInv k (mk n x, ComplexProjectiveSpace.mk 1 w) =
      ComplexProjectiveSpace.mk (2 * n + 1)
        ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (x <• ((sphereDirection 1 (x.1 k))⁻¹ * complexFin2SphereHomeomorphUnitQuat w))) := by
  dsimp [twistorTrivInv]
  rw [coe_twistorFiberHomeomorph_mk, quatCanonicalSection_mk k hx]
  congr 2
  apply Subtype.ext
  refine PiLp.ext fun j ↦ ?_
  simp [Sphere.coe_op_sphere_smul, mul_assoc]

private lemma continuousOn_twistorTrivInv {n : ℕ} (k : Fin (n + 1)) :
    ContinuousOn (twistorTrivInv k) (affineOpen k ×ˢ univ) := by
  have hprod : IsOpenQuotientMap
      (Prod.map (id : QuaternionicProjectiveSpace n → QuaternionicProjectiveSpace n)
        (ComplexProjectiveSpace.mk 1)) :=
    IsOpenQuotientMap.id.prodMap (ComplexProjectiveSpace.isOpenQuotientMap_mk 1)
  have hopen : IsOpen (affineOpen k ×ˢ (univ : Set (ComplexProjectiveSpace 1))) :=
    (isOpen_affineOpen k).prod isOpen_univ
  rw [hprod.isQuotientMap.continuousOn_isOpen_iff hopen]
  have hpre : Prod.map id (ComplexProjectiveSpace.mk 1) ⁻¹' (affineOpen k ×ˢ univ) =
      affineOpen k ×ˢ univ := by
    ext ⟨p, w⟩
    simp
  rw [hpre]
  have hmap : ContinuousOn
      (fun pw : QuaternionicProjectiveSpace n × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        ComplexProjectiveSpace.mk (2 * n + 1)
          ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
            ((quatCanonicalSection k pw.1) <• complexFin2SphereHomeomorphUnitQuat pw.2)))
      (affineOpen k ×ˢ univ) := by
    refine (ComplexProjectiveSpace.continuous_mk (2 * n + 1)).comp_continuousOn ?_
    refine (complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm.continuous.comp_continuousOn
      ?_
    exact ((continuous_op.comp
      (complexFin2SphereHomeomorphUnitQuat.continuous.comp continuous_snd)).continuousOn).smul
      ((continuousOn_quatCanonicalSection k).comp continuousOn_fst fun pw hpw ↦ hpw.1)
  refine hmap.congr fun ⟨p, w⟩ _ ↦ ?_
  exact coe_twistorFiberHomeomorph_mk (quatCanonicalSection k p) w

/-- Over each standard affine open $U_k = \{X_k \neq 0\} \subseteq \mathbb{HP}^n$, the explicit
local trivialization $T_k : \pi_{\mathrm{tw}}^{-1}(U_k) \simeq_t U_k \times \mathbb{CP}^1$ of
`twistorProj n` sending $[z]_{S^1}$ to
$([\Phi_n(z)]_{S^3}, [\Phi_0^{-1}(\lVert \Phi_n(z)_k \rVert^{-1} \Phi_n(z)_k)]_{S^1})$. -/
def twistorTrivialization {n : ℕ} (k : Fin (n + 1)) :
    Bundle.Trivialization (ComplexProjectiveSpace 1) (twistorProj n) where
  toFun y := (twistorProj n y, twistorFiberCoord k y)
  invFun := twistorTrivInv k
  source := twistorProj n ⁻¹' affineOpen k
  target := affineOpen k ×ˢ univ
  map_source' _ hy := ⟨hy, mem_univ _⟩
  map_target' pw hpw := by
    rcases pw with ⟨p, c⟩
    obtain ⟨x, rfl⟩ := mk_surjective n p
    obtain ⟨w, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 c
    have hx : mk n x ∈ affineOpen k := hpw.1
    rw [mem_preimage, twistorTrivInv_mk k hx w, twistorProj_mk, IsometryEquiv.apply_symm_apply,
      mk_op_smul]
    exact hx
  left_inv' y hy := by
    induction y using ComplexProjectiveSpace.inductionOn with
    | h z =>
      have hx :
          mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z) ∈ affineOpen k := by
        simpa only [mem_preimage, twistorProj_mk] using hy
      rw [twistorProj_mk, twistorFiberCoord_mk, twistorTrivInv_mk k hx,
        Homeomorph.apply_symm_apply, inv_mul_cancel, op_one, one_smul,
        IsometryEquiv.symm_apply_apply]
  right_inv' pw hpw := by
    rcases pw with ⟨p, c⟩
    obtain ⟨x, rfl⟩ := mk_surjective n p
    obtain ⟨w, rfl⟩ := ComplexProjectiveSpace.mk_surjective 1 c
    have hx : mk n x ∈ affineOpen k := hpw.1
    rw [twistorTrivInv_mk k hx w]
    refine Prod.ext ?_ ?_
    · rw [twistorProj_mk, IsometryEquiv.apply_symm_apply, mk_op_smul]
    · rw [twistorFiberCoord_mk, IsometryEquiv.apply_symm_apply,
        sphereDirection_op_smul_coord k _ hx, mul_inv_cancel_left,
        Homeomorph.symm_apply_apply]
  open_source := (isOpen_affineOpen k).preimage (continuous_twistorProj n)
  open_target := (isOpen_affineOpen k).prod isOpen_univ
  continuousOn_toFun :=
    (continuous_twistorProj n).continuousOn.prodMk (continuousOn_twistorFiberCoord k)
  continuousOn_invFun := continuousOn_twistorTrivInv k
  baseSet := affineOpen k
  open_baseSet := isOpen_affineOpen k
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The base set of `twistorTrivialization k` is `affineOpen k`. -/
@[simp, grind =]
theorem twistorTrivialization_baseSet {n : ℕ} (k : Fin (n + 1)) :
    (twistorTrivialization (n := n) k).baseSet = affineOpen k := by rfl

/-- Forward evaluation formula for `twistorTrivialization k` on a homogeneous representative
`z ∈ S^{4n+3}_ℂ`. -/
@[simp, grind =]
theorem twistorTrivialization_apply_mk {n : ℕ} (k : Fin (n + 1))
    (z : sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 2))) 1) :
    twistorTrivialization k (ComplexProjectiveSpace.mk (2 * n + 1) z) =
      (mk n ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z),
        ComplexProjectiveSpace.mk 1
          (complexFin2SphereHomeomorphUnitQuat.symm
            (sphereDirection 1 (((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv z :
              PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) k)))) :=
  Prod.ext (twistorProj_mk n z) (twistorFiberCoord_mk k z)

/-- Inverse evaluation formula for `twistorTrivialization k` on `([x]_{S^3}, [w]_{S^1})` over
`affineOpen k`. -/
@[simp, grind =]
theorem twistorTrivialization_symm_apply_mk {n : ℕ} (k : Fin (n + 1))
    {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hx : mk n x ∈ affineOpen k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (twistorTrivialization k).toOpenPartialHomeomorph.symm
        (mk n x, ComplexProjectiveSpace.mk 1 w) =
      ComplexProjectiveSpace.mk (2 * n + 1)
        ((complexEvenToQuaternionPiLp n).unitSphereIsometryEquiv.symm
          (x <• ((sphereDirection 1 (x.1 k))⁻¹ * complexFin2SphereHomeomorphUnitQuat w))) :=
  twistorTrivInv_mk k hx w

/-- **Local triviality of the twistor fibration**: every point of $\mathbb{HP}^n$ lies in the base
set of a local trivialization of `twistorProj n` with fiber $\mathbb{CP}^1$. -/
theorem exists_trivialization_twistorProj (n : ℕ) (p : QuaternionicProjectiveSpace n) :
    ∃ e : Bundle.Trivialization (ComplexProjectiveSpace 1) (twistorProj n), p ∈ e.baseSet :=
  let ⟨k, hk⟩ := exists_mem_affineOpen p
  ⟨twistorTrivialization k, by rwa [twistorTrivialization_baseSet]⟩

/-- **Serre fibration property of the twistor fibration**: the twistor projection
$\pi_{\mathrm{tw}} : \mathbb{CP}^{2n+1} \to \mathbb{HP}^n$ is a Serre fibration for every
$n \in \mathbb{N}$. -/
theorem twistorProj_mem_serreFibrations (n : ℕ) :
    TopCat.serreFibrations (TopCat.ofHom ⟨twistorProj n, continuous_twistorProj n⟩) :=
  TopCat.mem_serreFibrations_of_exists_trivialization (exists_trivialization_twistorProj n)

end LocalTrivializations

end TauCeti.QuaternionicProjectiveSpace

end
