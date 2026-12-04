module

public import PaperLib.Topology.QuaternionicProjectiveSpace.TwistorFibration.Basic

import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Exact

/-!
# Twistor Section Obstruction and Closed Complex Projective Embedding

Comparing fourth homotopy groups $\pi_4(\mathbb{CP}^{2n+1}) = 0$ and $\pi_4(\mathbb{HP}^n) \neq 0$
for $n \ge 1$ shows that the Penrose–Calabi twistor projection
$\pi_{\mathrm{tw}} : \mathbb{CP}^{2n+1} \to \mathbb{HP}^n$ admits neither a continuous global
section nor a continuous homotopy right inverse whenever $n \ge 1$, yielding a three-way equivalence
with $n = 0$.

In parallel, coordinatewise inclusion $\mathbb{C}^{n+1} \hookrightarrow \mathbb{H}^{n+1}$ descends
to a closed topological embedding $\iota_{\mathbb{C}, \mathbb{H}} : \mathbb{CP}^n \hookrightarrow
\mathbb{HP}^n$, which is surjective if and only if $n = 0$ (and has proper image if and only if
$1 \le n$).

## Main declarations

- `TauCeti.QuaternionicProjectiveSpace.not_exists_homotopic_id_twistorProj` and
  `TauCeti.QuaternionicProjectiveSpace.not_exists_section_twistorProj`: obstruction to continuous
  homotopy right inverses and global sections of `twistorProj n` for $n \ge 1$.
- `TauCeti.QuaternionicProjectiveSpace.tfae_exists_section_twistorProj`: three-way equivalence
  between continuous global sections of `twistorProj n`, continuous homotopy right inverses of
  `twistorProj n`, and `n = 0`.
- `TauCeti.QuaternionicProjectiveSpace.exists_section_twistorProj_iff` and
  `TauCeti.QuaternionicProjectiveSpace.exists_homotopic_id_twistorProj_iff`: sharp iff
  characterizations of sections and homotopy right inverses.
- `TauCeti.QuaternionicProjectiveSpace.complexToQuaternionicProj`: canonical complex projective
  inclusion `ComplexProjectiveSpace n → QuaternionicProjectiveSpace n`, proved to be a closed
  embedding (`isClosedEmbedding_complexToQuaternionicProj`) with sharp surjectivity/proper-image
  dichotomy (`surjective_complexToQuaternionicProj_iff`,
  `range_complexToQuaternionicProj_ssubset_univ_iff`).
-/

public section

noncomputable section

open Metric Module MulOpposite Set Topology
open scoped RightActions Quaternion Topology.Homotopy

namespace TauCeti.QuaternionicProjectiveSpace

section SectionObstructionAndComplexEmbedding

private lemma subsingleton_pi4_complexProjectiveSpace_odd (n : ℕ) [NeZero n]
    (y : ComplexProjectiveSpace (2 * n + 1)) :
    Subsingleton (HomotopyGroup (Option (Fin 3)) (ComplexProjectiveSpace (2 * n + 1)) y) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨w, rfl⟩ := ComplexProjectiveSpace.mk_surjective (2 * n + 1) y
  have hfinrank :
      finrank ℝ (EuclideanSpace ℂ (Fin (2 * n + 1 + 1))) = (4 * n + 3) + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  have hcard : Nat.card (Option (Fin 3)) < 4 * n + 3 := by
    have hc : Nat.card (Option (Fin 3)) = 4 := by simp
    omega
  have : Subsingleton
      (HomotopyGroup (Option (Fin 3))
        (sphere (0 : EuclideanSpace ℂ (Fin (2 * n + 1 + 1))) 1) w) :=
    subsingleton_homotopyGroup_sphere_of_lt hfinrank hcard w
  exact (ComplexProjectiveSpace.bijective_homotopyGroupMap_mk
    (N := Fin 3) w).surjective.subsingleton

private lemma nontrivial_pi4_quaternionicProjectiveSpace_of_neZero (n : ℕ) [NeZero n]
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    Nontrivial (HomotopyGroup (Option (Fin 3)) (QuaternionicProjectiveSpace n) (mk n v)) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hfinrank : finrank ℝ ℍ = 1 + 3 := Quaternion.finrank_eq_four
  have : Nontrivial (π_ 3 (sphere (0 : ℍ) 1) 1) :=
    nontrivial_homotopyGroup_sphere (n := 1) hfinrank 1
  exact (hopfBoundaryMulEquiv (N := Fin 3) v (by simp; omega)).toEquiv.nontrivial

/-- For $n \ge 1$, the twistor projection $\pi_{\mathrm{tw}} : \mathbb{CP}^{2n+1} \to \mathbb{HP}^n$
admits no continuous homotopy right inverse. -/
theorem not_exists_homotopic_id_twistorProj (n : ℕ) [NeZero n] :
    ¬ ∃ s : C(QuaternionicProjectiveSpace n, ComplexProjectiveSpace (2 * n + 1)),
      ContinuousMap.Homotopic
        ((⟨twistorProj n, continuous_twistorProj n⟩ :
          C(ComplexProjectiveSpace (2 * n + 1), QuaternionicProjectiveSpace n)).comp s)
        (ContinuousMap.id (QuaternionicProjectiveSpace n)) := by
  rintro ⟨s, ⟨H⟩⟩
  let v₀ : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
    ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩
  let x₀ : QuaternionicProjectiveSpace n := mk n v₀
  have hinj :
      Function.Injective (HomotopyGroup.map (N := Option (Fin 3)) s (rfl : s x₀ = s x₀)) :=
    (HomotopyGroup.map_comp_map_bijective_of_homotopy_id
      (N := Option (Fin 3)) H x₀).injective.of_comp
  have : Subsingleton
      (HomotopyGroup (Option (Fin 3)) (ComplexProjectiveSpace (2 * n + 1)) (s x₀)) :=
    subsingleton_pi4_complexProjectiveSpace_odd n (s x₀)
  have : Nontrivial (HomotopyGroup (Option (Fin 3)) (QuaternionicProjectiveSpace n) x₀) :=
    nontrivial_pi4_quaternionicProjectiveSpace_of_neZero n v₀
  obtain ⟨a, b, hab⟩ := exists_pair_ne
    (HomotopyGroup (Option (Fin 3)) (QuaternionicProjectiveSpace n) x₀)
  exact hab (hinj (Subsingleton.elim _ _))

/-- For $n \ge 1$, the twistor projection $\pi_{\mathrm{tw}} : \mathbb{CP}^{2n+1} \to \mathbb{HP}^n$
admits no continuous global section. -/
theorem not_exists_section_twistorProj (n : ℕ) [NeZero n] :
    ¬ ∃ s : C(QuaternionicProjectiveSpace n, ComplexProjectiveSpace (2 * n + 1)),
      ∀ p, twistorProj n (s p) = p := by
  rintro ⟨s, hs⟩
  refine not_exists_homotopic_id_twistorProj n ⟨s, ?_⟩
  have heq :
      (⟨twistorProj n, continuous_twistorProj n⟩ :
        C(ComplexProjectiveSpace (2 * n + 1), QuaternionicProjectiveSpace n)).comp s =
      ContinuousMap.id (QuaternionicProjectiveSpace n) :=
    ContinuousMap.ext hs
  rw [heq]

/-- **Twistor section obstruction (`List.TFAE`)**: for every $n \in \mathbb{N}$, the following three
conditions are equivalent:
1. `twistorProj n` admits a continuous global section;
2. `twistorProj n` admits a continuous homotopy right inverse;
3. `n = 0`. -/
theorem tfae_exists_section_twistorProj (n : ℕ) :
    List.TFAE
      [∃ s : C(QuaternionicProjectiveSpace n, ComplexProjectiveSpace (2 * n + 1)),
          ∀ p, twistorProj n (s p) = p,
        ∃ s : C(QuaternionicProjectiveSpace n, ComplexProjectiveSpace (2 * n + 1)),
          ContinuousMap.Homotopic
            ((⟨twistorProj n, continuous_twistorProj n⟩ :
              C(ComplexProjectiveSpace (2 * n + 1), QuaternionicProjectiveSpace n)).comp s)
            (ContinuousMap.id (QuaternionicProjectiveSpace n)),
        n = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have heq :
        (⟨twistorProj n, continuous_twistorProj n⟩ :
          C(ComplexProjectiveSpace (2 * n + 1), QuaternionicProjectiveSpace n)).comp s =
        ContinuousMap.id (QuaternionicProjectiveSpace n) :=
      ContinuousMap.ext hs
    rw [heq]
  tfae_have 2 → 3 := by
    intro h
    by_contra hn
    have : NeZero n := ⟨hn⟩
    exact not_exists_homotopic_id_twistorProj n h
  tfae_have 3 → 1 := by
    rintro rfl
    let y₀ : ComplexProjectiveSpace 1 := Classical.arbitrary (ComplexProjectiveSpace 1)
    exact ⟨ContinuousMap.const _ y₀, fun p ↦ Subsingleton.elim _ _⟩
  tfae_finish

/-- Sharp characterization: `twistorProj n` admits a continuous global section if and only if
$n = 0$. -/
theorem exists_section_twistorProj_iff (n : ℕ) :
    (∃ s : C(QuaternionicProjectiveSpace n, ComplexProjectiveSpace (2 * n + 1)),
      ∀ p, twistorProj n (s p) = p) ↔ n = 0 :=
  (tfae_exists_section_twistorProj n).out 1 3

/-- Sharp characterization: `twistorProj n` admits a continuous homotopy right inverse if and only
if $n = 0$. -/
theorem exists_homotopic_id_twistorProj_iff (n : ℕ) :
    (∃ s : C(QuaternionicProjectiveSpace n, ComplexProjectiveSpace (2 * n + 1)),
      ContinuousMap.Homotopic
        ((⟨twistorProj n, continuous_twistorProj n⟩ :
          C(ComplexProjectiveSpace (2 * n + 1), QuaternionicProjectiveSpace n)).comp s)
        (ContinuousMap.id (QuaternionicProjectiveSpace n))) ↔ n = 0 :=
  (tfae_exists_section_twistorProj n).out 2 3

private lemma norm_coeComplex (w : ℂ) : ‖(w : ℍ)‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private def circleToUnitQuat (u : sphere (0 : ℂ) 1) : sphere (0 : ℍ) 1 :=
  ⟨(u : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_coeComplex]
    exact mem_sphere_zero_iff_norm.1 u.2⟩

private lemma unitSphereMap_complexToQuaternion_smul (n : ℕ) (u : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (complexToQuaternionPiLp n).unitSphereMap (u • z) =
      (complexToQuaternionPiLp n).unitSphereMap z <• circleToUnitQuat u := by
  apply Subtype.ext
  rw [LinearIsometry.coe_unitSphereMap_apply, Sphere.coe_sphere_smul,
    Sphere.coe_op_sphere_smul, LinearIsometry.coe_unitSphereMap_apply, unop_op]
  exact complexToQuaternionPiLp_smul n (u : ℂ) z.1

/-- The **canonical complex projective inclusion**
$\iota_{\mathbb{C}, \mathbb{H}} : \mathbb{CP}^n \to \mathbb{HP}^n$ induced by the coordinatewise
embedding `complexToQuaternionPiLp n` of $\mathbb{C}^{n+1}$ into $\mathbb{H}^{n+1}$. -/
def complexToQuaternionicProj (n : ℕ) :
    ComplexProjectiveSpace n → QuaternionicProjectiveSpace n :=
  ComplexProjectiveSpace.lift n
    (fun z ↦ mk n ((complexToQuaternionPiLp n).unitSphereMap z))
    fun u z ↦ by rw [unitSphereMap_complexToQuaternion_smul, mk_op_smul]

/-- Unfolding formula for `complexToQuaternionicProj`. -/
theorem complexToQuaternionicProj_def (n : ℕ) :
    complexToQuaternionicProj n =
      ComplexProjectiveSpace.lift n
        (fun z ↦ mk n ((complexToQuaternionPiLp n).unitSphereMap z))
        (fun u z ↦ by rw [unitSphereMap_complexToQuaternion_smul, mk_op_smul]) := by rfl

/-- Evaluating `complexToQuaternionicProj n` on a homogeneous representative `[z]_{S^1}`. -/
@[simp, grind =]
theorem complexToQuaternionicProj_mk (n : ℕ)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    complexToQuaternionicProj n (ComplexProjectiveSpace.mk n z) =
      mk n ((complexToQuaternionPiLp n).unitSphereMap z) :=
  ComplexProjectiveSpace.lift_mk n _ _ z

/-- The complex projective inclusion `complexToQuaternionicProj n` is continuous. -/
@[fun_prop]
theorem continuous_complexToQuaternionicProj (n : ℕ) :
    Continuous (complexToQuaternionicProj n) := by
  rw [(ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  exact ((continuous_mk n).comp (complexToQuaternionPiLp n).continuous_unitSphereMap).congr
    fun z ↦ (complexToQuaternionicProj_mk n z).symm

private lemma coeComplex_inv (w : ℂ) : ((w⁻¹ : ℂ) : ℍ) = (w : ℍ)⁻¹ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwH : (w : ℍ) ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [norm_coeComplex]; exact norm_ne_zero_iff.2 hw)
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Quaternion.coeComplex_mul, inv_mul_cancel₀ hw, Quaternion.coeComplex_one]

/-- The complex projective inclusion `complexToQuaternionicProj n` is injective for every
$n \in \mathbb{N}$. -/
theorem complexToQuaternionicProj_injective (n : ℕ) :
    Function.Injective (complexToQuaternionicProj n) := by
  intro p₁ p₂ h
  induction p₁ using ComplexProjectiveSpace.inductionOn with | h z => ?_
  induction p₂ using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [complexToQuaternionicProj_mk, complexToQuaternionicProj_mk] at h
  obtain ⟨q, hq⟩ := (mk_eq_mk_iff n _ _).1 h
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), w.1 k ≠ 0 := by
    by_contra! h0
    exact ne_zero_of_mem_unit_sphere w (PiLp.ext h0)
  have hk_eq := congrArg (fun v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ v.1 k) hq
  simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
    LinearIsometry.coe_unitSphereMap_apply, complexToQuaternionPiLp_apply] at hk_eq
  have hwH : (w.1 k : ℍ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_coeComplex]; exact norm_ne_zero_iff.2 hk)
  let u₀ : ℂ := (w.1 k)⁻¹ * z.1 k
  have hq_eq : (q : ℍ) = (u₀ : ℍ) := by
    calc
      (q : ℍ) = (w.1 k : ℍ)⁻¹ * ((w.1 k : ℍ) * (q : ℍ)) := (inv_mul_cancel_left₀ hwH _).symm
      _ = (w.1 k : ℍ)⁻¹ * (z.1 k : ℍ) := by rw [hk_eq]
      _ = (((w.1 k)⁻¹ : ℂ) : ℍ) * (z.1 k : ℍ) := by rw [coeComplex_inv]
      _ = (u₀ : ℍ) := (Quaternion.coeComplex_mul _ _).symm
  have hu_norm : ‖u₀‖ = 1 := by
    rw [← norm_coeComplex, ← hq_eq]
    exact mem_sphere_zero_iff_norm.1 q.2
  refine (ComplexProjectiveSpace.mk_eq_mk_iff n z w).2
    ⟨⟨u₀, mem_sphere_zero_iff_norm.2 hu_norm⟩, Subtype.ext (PiLp.ext fun j ↦ ?_)⟩
  have hj_eq := congrArg (fun v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦ v.1 j) hq
  simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
    LinearIsometry.coe_unitSphereMap_apply, complexToQuaternionPiLp_apply, hq_eq,
    ← Quaternion.coeComplex_mul] at hj_eq
  have hcomplex : w.1 j * u₀ = z.1 j :=
    Complex.ext (congrArg QuaternionAlgebra.re hj_eq) (congrArg QuaternionAlgebra.imI hj_eq)
  simpa [Sphere.coe_sphere_smul, mul_comm] using hcomplex

/-- The complex projective inclusion $\iota_{\mathbb{C}, \mathbb{H}} : \mathbb{CP}^n \to
\mathbb{HP}^n$ is a closed topological embedding for every $n \in \mathbb{N}$. -/
theorem isClosedEmbedding_complexToQuaternionicProj (n : ℕ) :
    IsClosedEmbedding (complexToQuaternionicProj n) :=
  (continuous_complexToQuaternionicProj n).isClosedEmbedding
    (complexToQuaternionicProj_injective n)

/-- Sharp surjectivity dichotomy: `complexToQuaternionicProj n` is surjective if and only if
$n = 0$. -/
@[simp, grind =]
theorem surjective_complexToQuaternionicProj_iff (n : ℕ) :
    Function.Surjective (complexToQuaternionicProj n) ↔ n = 0 := by
  refine ⟨fun hsurj ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    exfalso
    let pJ : QuaternionicProjectiveSpace n :=
      affineParam 0 (Pi.single ⟨0, hn⟩ (⟨0, 0, 1, 0⟩ : ℍ))
    obtain ⟨x, hx⟩ := hsurj pJ
    obtain ⟨z, rfl⟩ := ComplexProjectiveSpace.mk_surjective n x
    have hrat := congrArg (ratio 0 ⟨1, by omega⟩) hx
    rw [complexToQuaternionicProj_mk, ratio_mk, LinearIsometry.coe_unitSphereMap_apply,
      complexToQuaternionPiLp_apply, complexToQuaternionPiLp_apply, ← coeComplex_inv,
      ← Quaternion.coeComplex_mul] at hrat
    have hpJ : ratio 0 ⟨1, by omega⟩ pJ = ⟨0, 0, 1, 0⟩ := by
      simp only [pJ, ratio_affineParam]
      have h0 : Fin.insertNth (α := fun _ ↦ ℍ) (0 : Fin (n + 1)) 1
          (Pi.single ⟨0, hn⟩ (⟨0, 0, 1, 0⟩ : ℍ)) 0 = 1 :=
        Fin.insertNth_apply_same 0 1 _
      have h1 : Fin.insertNth (α := fun _ ↦ ℍ) (0 : Fin (n + 1)) 1
          (Pi.single ⟨0, hn⟩ (⟨0, 0, 1, 0⟩ : ℍ)) ((0 : Fin (n + 1)).succAbove ⟨0, hn⟩) =
          ⟨0, 0, 1, 0⟩ := by
        rw [Fin.insertNth_apply_succAbove, Pi.single_eq_same]
      have hsucc : (0 : Fin (n + 1)).succAbove ⟨0, hn⟩ = ⟨1, by omega⟩ := rfl
      rw [hsucc] at h1
      rw [h0, h1, inv_one, mul_one]
    rw [hpJ] at hrat
    have himJ := congrArg QuaternionAlgebra.imJ hrat
    simp at himJ
  · rintro rfl
    intro p
    exact ⟨Classical.arbitrary (ComplexProjectiveSpace 0), Subsingleton.elim _ _⟩

/-- Sharp proper-image dichotomy: the image of `complexToQuaternionicProj n` is a proper subset of
$\mathbb{HP}^n$ if and only if $1 \le n$. -/
@[simp, grind =]
theorem range_complexToQuaternionicProj_ssubset_univ_iff (n : ℕ) :
    range (complexToQuaternionicProj n) ⊂ univ ↔ 1 ≤ n := by
  rw [ssubset_univ_iff, ne_eq, range_eq_univ, surjective_complexToQuaternionicProj_iff]
  omega

end SectionObstructionAndComplexEmbedding

end TauCeti.QuaternionicProjectiveSpace

end
