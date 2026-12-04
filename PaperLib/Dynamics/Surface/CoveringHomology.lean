module

public import PaperLib.Dynamics.Surface.IntersectionForm
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Covering Pushforward, Transfer Pullback, and Symplectic Holonomy Splitting

Building on `PaperLib.Dynamics.Surface.IntersectionForm`, this module develops the covariant
homological pushforward $p_* : H_1(O_1; R) \to_R H_1(O_2; R)$ and contravariant preimage-sum
transfer pullback $p^* : H_1(O_2; R) \to_R H_1(O_1; R)$ along combinatorial origami coverings
$p : O_1 \to O_2$, establishes projection adjointness
$\omega_{O_1}(p^*(\alpha), \beta) = \omega_{O_2}(\alpha, p_*(\beta))$ and the fiber-degree identity
$p_* \circ p^* = d \cdot \mathrm{id}_{H_1(O_2; R)}$, defines the torus holonomy map
$\mathrm{hol}_O : H_1(O; R) \to_R (\mathrm{Fin}\,2 \to R)$, the zero-holonomy submodule
$H_1^{(0)}(O; R)$, and the standard holonomy submodule $H_1^{\mathrm{st}}(O; R)$, and proves the
$\omega_O$-orthogonal symplectic direct-sum decomposition
$H_1(O; K) = H_1^{\mathrm{st}}(O; K) \oplus H_1^{(0)}(O; K)$ of dimensions $2 + (2 g(O) - 2)$ over
characteristic-zero fields.

## Main declarations

- `Dynamics.Origami.chain1Pushforward`, `Dynamics.Origami.IsCovering.homologyPushforward`:
  chain-level and homological pushforward along an origami covering, with identity and composition
  functoriality.
- `Dynamics.Origami.chain1Pullback`, `Dynamics.Origami.IsCovering.homologyPullback`: preimage-sum
  chain and homological transfer pullback on finite square carriers, with identity and composition
  functoriality.
- `Dynamics.Origami.IsCovering.intersectionForm_pullback_left`,
  `Dynamics.Origami.IsCovering.intersectionForm_pullback_right`,
  `Dynamics.Origami.IsCovering.homologyPushforward_comp_homologyPullback`,
  `Dynamics.Origami.IsCovering.homologyPushforward_homologyPullback`,
  `Dynamics.Origami.IsCovering.intersectionForm_pullback_pullback`: projection adjointness and
  fiber-degree transfer formulas.
- `Dynamics.Origami.IsCovering.injective_homologyPullback`,
  `Dynamics.Origami.IsCovering.isCompl_range_homologyPullback_ker_homologyPushforward`,
  `Dynamics.Origami.IsCovering.orthogonal_range_homologyPullback`,
  `Dynamics.Origami.IsCovering.orthogonal_ker_homologyPushforward`: general symplectic splitting
  along coverings over characteristic-zero fields.
- `Dynamics.Origami.chain1Holonomy`, `Dynamics.Origami.holonomyMap`,
  `Dynamics.Origami.zeroHolonomySubmodule`, `Dynamics.Origami.stdHolonomySubmodule`,
  `Dynamics.Origami.isCompl_stdHolonomySubmodule_zeroHolonomySubmodule`,
  `Dynamics.Origami.orthogonal_stdHolonomySubmodule`,
  `Dynamics.Origami.orthogonal_zeroHolonomySubmodule`,
  `Dynamics.Origami.finrank_stdHolonomySubmodule`,
  `Dynamics.Origami.finrank_zeroHolonomySubmodule`,
  `Dynamics.Origami.nondegenerate_restrict_zeroHolonomySubmodule`: torus holonomy and symplectic
  direct-sum decomposition $H_1(O; K) = H_1^{\mathrm{st}}(O; K) \oplus H_1^{(0)}(O; K)$.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section CoveringPushforward

/-- Chain-level pushforward $p_\# : C_1(O_1; R) \to_R C_1(O_2; R)$ along a square map
$p : \mathrm{Sq}_1 \to \mathrm{Sq}_2$, sending $e_{s_1, i} \mapsto e_{p(s_1), i}$. -/
noncomputable def chain1Pushforward {Sq₁ Sq₂ : Type*} (O₁ : Origami Sq₁) (O₂ : Origami Sq₂)
    (p : Sq₁ → Sq₂) (R : Type*) [CommRing R] : O₁.Chain1 R →ₗ[R] O₂.Chain1 R :=
  Finsupp.lmapDomain R R (Prod.map p _root_.id)

/-- Definitional formula for `O₁.chain1Pushforward O₂ p R`. -/
lemma chain1Pushforward_def {Sq₁ Sq₂ : Type*} (O₁ : Origami Sq₁) (O₂ : Origami Sq₂)
    (p : Sq₁ → Sq₂) (R : Type*) [CommRing R] :
    O₁.chain1Pushforward O₂ p R = Finsupp.lmapDomain R R (Prod.map p _root_.id) := rfl

/-- Evaluation of `O₁.chain1Pushforward O₂ p R` on a single-edge $1$-chain. -/
@[simp, grind =]
lemma chain1Pushforward_single {Sq₁ Sq₂ : Type*} (O₁ : Origami Sq₁) (O₂ : Origami Sq₂)
    (p : Sq₁ → Sq₂) (R : Type*) [CommRing R] (s₁ : Sq₁) (i : Fin 2) (r : R) :
    O₁.chain1Pushforward O₂ p R (Finsupp.single (s₁, i) r) = Finsupp.single (p s₁, i) r := by
  simp [chain1Pushforward_def, Finsupp.mapDomain_single]

/-- Evaluation of `O₁.chain1Pushforward O₂ p R` on a basis $1$-chain `O₁.chain1Basis R s₁ i`. -/
@[simp, grind =]
lemma chain1Pushforward_chain1Basis {Sq₁ Sq₂ : Type*} (O₁ : Origami Sq₁) (O₂ : Origami Sq₂)
    (p : Sq₁ → Sq₂) (R : Type*) [CommRing R] (s₁ : Sq₁) (i : Fin 2) :
    O₁.chain1Pushforward O₂ p R (O₁.chain1Basis R s₁ i) = O₂.chain1Basis R (p s₁) i := by
  rw [O₁.chain1Basis_def, O₂.chain1Basis_def, chain1Pushforward_single]

/-- Along an origami covering $p : O_1 \to O_2$, chain pushforward maps Fox–Schreier word chains
$c_{O_1}(w, s_1)$ to $c_{O_2}(w, p(s_1))$. -/
lemma IsCovering.chain1Pushforward_schreierChain {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s₁ : Sq₁) :
    O₁.chain1Pushforward O₂ p R (O₁.schreierChain R w s₁) = O₂.schreierChain R w (p s₁) := by
  induction w using FreeGroup.induction_on generalizing s₁ with
  | one => simp
  | of i => simp
  | inv_of i _ =>
    rw [O₁.schreierChain_inv, O₂.schreierChain_inv, map_neg, O₁.schreierChain_of,
      O₂.schreierChain_of, chain1Pushforward_single, hp.map_freeMonodromyHom]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [O₁.schreierChain_mul, O₂.schreierChain_mul, map_add, ih₁, ih₂, hp.map_freeMonodromyHom]

/-- Along an origami covering $p : O_1 \to O_2$, `chain1Pushforward` intertwines the first
cellular boundary operators $\partial_1$. -/
lemma IsCovering.boundary1_comp_chain1Pushforward {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] :
    (O₂.boundary1 R).comp (O₁.chain1Pushforward O₂ p R) =
      (Finsupp.lmapDomain R R p).comp (O₁.boundary1 R) := by
  refine Finsupp.lhom_ext' fun ⟨s₁, i⟩ ↦ LinearMap.ext fun r ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, chain1Pushforward_single,
      boundary1_single, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hp.map_σa, hp.map_σb]

/-- Along an origami covering $p : O_1 \to O_2$, `chain1Pushforward` preserves cellular $1$-cycles.
-/
lemma IsCovering.chain1Pushforward_mem_cycle1 {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R]
    {x : O₁.Chain1 R} (hx : x ∈ O₁.Cycle1 R) :
    O₁.chain1Pushforward O₂ p R x ∈ O₂.Cycle1 R := by
  rw [O₂.mem_cycle1_iff]
  have hc := LinearMap.congr_fun (hp.boundary1_comp_chain1Pushforward R) x
  simpa [(O₁.mem_cycle1_iff R x).mp hx] using hc

/-- Along an origami covering $p : O_1 \to O_2$, `chain1Pushforward` maps cellular $1$-boundaries
into `O₂.Boundary1 R`. -/
lemma IsCovering.chain1Pushforward_boundary2_mem {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R]
    (w : O₁.Chain2 R) :
    O₁.chain1Pushforward O₂ p R (O₁.boundary2 R w) ∈ O₂.Boundary1 R := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact (O₂.Boundary1 R).add_mem ih₁ ih₂
  | single v r =>
    obtain ⟨s₁, rfl⟩ := O₁.vertexMk_surjective v
    rw [boundary2_single, map_smul]
    refine (O₂.Boundary1 R).smul_mem r ?_
    rw [vertexBoundaryChain_vertexMk, hp.chain1Pushforward_schreierChain]
    rcases hp.vertexRamification_vertexMap_dvd (O₁.vertexMk s₁) with ⟨q, hq⟩
    rw [hp.vertexMap_vertexMk] at hq
    set m₂ := O₂.vertexRamification (O₂.vertexMk (p s₁))
    have hfix_m₂ : (O₂.freeMonodromyHom cornerWord ^ m₂) (p s₁) = p s₁ := by
      rw [freeMonodromyHom_cornerWord, show m₂ = Function.minimalPeriod O₂.cornerPerm (p s₁) from
        O₂.vertexRamification_vertexMk (p s₁)]
      exact O₂.cornerPerm.pow_minimalPeriod (p s₁)
    rw [hq, O₂.schreierChain_pow_mul R cornerWord m₂ q (p s₁) hfix_m₂]
    exact ⟨Finsupp.single (O₂.vertexMk (p s₁)) (q : R), by simp [m₂]⟩

/-- Covariant homological pushforward $p_* : H_1(O_1; R) \to_R H_1(O_2; R)$ induced by an origami
covering $p : O_1 \to O_2$. -/
noncomputable def IsCovering.homologyPushforward {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] :
    O₁.Homology1 R →ₗ[R] O₂.Homology1 R :=
  O₁.homologyLift R
    ((O₂.homologyMk R).comp
      (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (O₂.Cycle1 R)
        ((O₁.chain1Pushforward O₂ p R).comp (O₁.Cycle1 R).subtype)
        fun z ↦ hp.chain1Pushforward_mem_cycle1 R z.2))
    fun w ↦ (O₂.homologyMk_eq_zero_iff R _).mpr (hp.chain1Pushforward_boundary2_mem R w)

/-- Definitional formula for `hp.homologyPushforward R`. -/
lemma IsCovering.homologyPushforward_def {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] :
    hp.homologyPushforward R =
      O₁.homologyLift R
        ((O₂.homologyMk R).comp
          (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (O₂.Cycle1 R)
            ((O₁.chain1Pushforward O₂ p R).comp (O₁.Cycle1 R).subtype)
            fun z ↦ hp.chain1Pushforward_mem_cycle1 R z.2))
        (fun w ↦ (O₂.homologyMk_eq_zero_iff R _).mpr
          (hp.chain1Pushforward_boundary2_mem R w)) := rfl

/-- Evaluation of `hp.homologyPushforward R` on the homology class of a $1$-cycle. -/
@[simp, grind =]
lemma IsCovering.homologyPushforward_homologyMk {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R]
    (z : O₁.Cycle1 R) :
    hp.homologyPushforward R (O₁.homologyMk R z) =
      O₂.homologyMk R
        ⟨O₁.chain1Pushforward O₂ p R z.1, hp.chain1Pushforward_mem_cycle1 R z.2⟩ := rfl

/-- Covariant identity law $(\mathrm{id})_* = \mathrm{id}$ for
`IsCovering.homologyPushforward`. -/
@[simp, grind =]
theorem IsCovering.homologyPushforward_id {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] :
    (IsCovering.id O).homologyPushforward R = LinearMap.id := by
  refine O.homology_hom_ext R fun z ↦ ?_
  have hid : O.chain1Pushforward O _root_.id R = LinearMap.id := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    simp
  simp only [homologyPushforward_homologyMk, LinearMap.id_apply]
  congr 1
  ext1
  exact LinearMap.congr_fun hid z.1

/-- Covariant composition law $(q \circ p)_* = q_* \circ p_*$ for
`IsCovering.homologyPushforward`. -/
theorem IsCovering.homologyPushforward_comp {Sq₁ Sq₂ Sq₃ : Type*} {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {O₃ : Origami Sq₃} {q : Sq₂ → Sq₃} {p : Sq₁ → Sq₂}
    (hq : IsCovering O₂ O₃ q) (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] :
    (hq.comp hp).homologyPushforward R =
      (hq.homologyPushforward R).comp (hp.homologyPushforward R) := by
  refine O₁.homology_hom_ext R fun z ↦ ?_
  have hcomp : O₁.chain1Pushforward O₃ (q ∘ p) R =
      (O₂.chain1Pushforward O₃ q R).comp (O₁.chain1Pushforward O₂ p R) := by
    refine Finsupp.lhom_ext' fun ⟨s₁, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    simp
  simp only [homologyPushforward_homologyMk, LinearMap.comp_apply]
  congr 1
  ext1
  exact LinearMap.congr_fun hcomp z.1

end CoveringPushforward

section CoveringPullbackAndAdjointness

/-- Preimage-sum chain transfer pullback $p^\# : C_1(O_2; R) \to_R C_1(O_1; R)$ along a square map
$p : \mathrm{Sq}_1 \to \mathrm{Sq}_2$ with finite upstairs square set `Sq₁`. -/
noncomputable def chain1Pullback {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) (R : Type*) [CommRing R] :
    O₂.Chain1 R →ₗ[R] O₁.Chain1 R :=
  Finsupp.linearCombination R fun e₂ ↦
    ∑ s₁ ∈ (Set.toFinite {s₁ : Sq₁ | p s₁ = e₂.1}).toFinset, Finsupp.single (s₁, e₂.2) 1

/-- Definitional formula for `O₁.chain1Pullback O₂ p R`. -/
lemma chain1Pullback_def {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) (R : Type*) [CommRing R] :
    O₁.chain1Pullback O₂ p R =
      Finsupp.linearCombination R fun e₂ ↦
        ∑ s₁ ∈ (Set.toFinite {s₁ : Sq₁ | p s₁ = e₂.1}).toFinset,
          Finsupp.single (s₁, e₂.2) 1 := rfl

/-- Pointwise evaluation of `O₁.chain1Pullback O₂ p R` at `(s₁, i)` equals `x (p s₁, i)`. -/
@[simp, grind =]
lemma chain1Pullback_apply {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) (R : Type*) [CommRing R]
    (x : O₂.Chain1 R) (s₁ : Sq₁) (i : Fin 2) :
    O₁.chain1Pullback O₂ p R x (s₁, i) = x (p s₁, i) := by
  classical
  have hlin : (Finsupp.lapply (R := R) (s₁, i)).comp (O₁.chain1Pullback O₂ p R) =
      Finsupp.lapply (R := R) (p s₁, i) := by
    refine Finsupp.lhom_ext' fun ⟨s₂, j⟩ ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, chain1Pullback_def,
      Finsupp.linearCombination_single, map_smul, Finsupp.lapply_apply, smul_eq_mul]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Prod.mk.injEq]
    by_cases hij : j = i
    · subst hij
      simp only [and_true]
      by_cases hp_eq : p s₁ = s₂
      · subst hp_eq
        simp [Finset.sum_ite_eq']
      · have hne : s₂ ≠ p s₁ := Ne.symm hp_eq
        simp [hp_eq, hne]
    · simp [hij]
  exact LinearMap.congr_fun hlin x

/-- Along an origami covering $p : O_1 \to O_2$ with finite upstairs square set `Sq₁`,
`chain1Pullback` preserves cellular $1$-cycles. -/
lemma IsCovering.chain1Pullback_mem_cycle1 {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] {x : O₂.Chain1 R}
    (hx : x ∈ O₂.Cycle1 R) :
    O₁.chain1Pullback O₂ p R x ∈ O₁.Cycle1 R := by
  rw [O₁.mem_cycle1_iff]
  ext s₁
  rw [O₁.boundary1_apply R, chain1Pullback_apply, chain1Pullback_apply, chain1Pullback_apply,
    chain1Pullback_apply, hp.map_σa_inv, hp.map_σb_inv, ← O₂.boundary1_apply R x (p s₁),
    (O₂.mem_cycle1_iff R x).mp hx, Finsupp.zero_apply, Finsupp.zero_apply]

/-- Along an origami covering $p : O_1 \to O_2$ with finite upstairs square set `Sq₁`,
`chain1Pullback` maps cellular $1$-boundaries into `O₁.Boundary1 R`. -/
lemma IsCovering.chain1Pullback_boundary2_mem {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (w : O₂.Chain2 R) :
    O₁.chain1Pullback O₂ p R (O₂.boundary2 R w) ∈ O₁.Boundary1 R := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact (O₁.Boundary1 R).add_mem ih₁ ih₂
  | single v₂ r =>
    rw [boundary2_single, map_smul]
    refine (O₁.Boundary1 R).smul_mem r ?_
    by_cases hv₂ : {t₂ : Sq₂ | O₂.vertexMk t₂ = v₂}.Finite
    · let u₁ : O₁.Chain2 R :=
        ∑ v₁ ∈ Finset.univ.filter (fun v₁ : O₁.Vertices ↦ hp.vertexMap v₁ = v₂),
          Finsupp.single v₁ 1
      have hu₁ : ∀ v₁ : O₁.Vertices, u₁ v₁ = if hp.vertexMap v₁ = v₂ then 1 else 0 := fun v₁ ↦ by
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply]
        by_cases hv_eq : hp.vertexMap v₁ = v₂
        · simp [hv_eq]
        · simp only [hv_eq, ↓reduceIte]
          exact Finset.sum_eq_zero fun x hx ↦ by
            have hne : x ≠ v₁ := fun h ↦ hv_eq (h ▸ (Finset.mem_filter.mp hx).2)
            simp [hne]
      refine ⟨u₁, ?_⟩
      ext ⟨s₁, i⟩
      rw [chain1Pullback_apply, O₂.vertexBoundaryChain_eq_sum_of_finite R hv₂,
        Finsupp.finsetSum_apply]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [O₁.boundary2_apply_zero, hu₁, hu₁, hp.vertexMap_vertexMk, hp.vertexMap_vertexMk,
          hp.map_σb_inv]
        simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply, Prod.mk.injEq, one_ne_zero, and_false, and_true, ↓reduceIte,
          zero_add, sub_zero]
        rw [Finset.sum_sub_distrib]
        have heq_b : ∀ t : Sq₂, (O₂.σb t = p s₁) ↔ (t = O₂.σb⁻¹ (p s₁)) := fun t ↦
          ⟨fun h ↦ h ▸ (O₂.σb.symm_apply_apply t).symm,
            fun h ↦ h ▸ O₂.σb.apply_symm_apply (p s₁)⟩
        simp_rw [heq_b]
        simp [Finset.sum_ite_eq']
      · rw [O₁.boundary2_apply_one, hu₁, hu₁, hp.vertexMap_vertexMk, hp.vertexMap_vertexMk,
          hp.map_σa_inv]
        simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply, Prod.mk.injEq, zero_ne_one, and_false, and_true, ↓reduceIte,
          add_zero, sub_zero]
        rw [Finset.sum_sub_distrib]
        have heq_a : ∀ t : Sq₂, (O₂.σa t = p s₁) ↔ (t = O₂.σa⁻¹ (p s₁)) := fun t ↦
          ⟨fun h ↦ h ▸ (O₂.σa.symm_apply_apply t).symm,
            fun h ↦ h ▸ O₂.σa.apply_symm_apply (p s₁)⟩
        simp_rw [heq_a]
        simp [Finset.sum_ite_eq']
    · obtain ⟨s₂, rfl⟩ := O₂.vertexMk_surjective v₂
      have hm0 : O₂.vertexRamification (O₂.vertexMk s₂) = 0 := by
        rw [vertexRamification_vertexMk]
        by_contra hm_ne
        have hm_pos : 0 < Function.minimalPeriod O₂.cornerPerm s₂ := Nat.pos_of_ne_zero hm_ne
        apply hv₂
        refine ((Finset.range (Function.minimalPeriod O₂.cornerPerm s₂)).finite_toSet.image
          fun k : ℕ ↦ (O₂.cornerPerm ^ k) s₂).subset fun t₂ ht₂ ↦ ?_
        rcases (O₂.vertexMk_eq_iff s₂ t₂).mp ht₂.symm with ⟨z, rfl⟩
        let m := Function.minimalPeriod O₂.cornerPerm s₂
        have hm_z : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_ne
        let r₀ := (z % (m : ℤ)).toNat
        have hr0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_z
        have hrm : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm_pos)
        refine ⟨r₀, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        have hz : z = (m : ℤ) * (z / (m : ℤ)) + (r₀ : ℤ) := by
          have hdiv := Int.mul_ediv_add_emod z (m : ℤ)
          have hrt : ((r₀ : ℕ) : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr0
          omega
        have hfix_zpow : ∀ q : ℤ, (O₂.cornerPerm ^ ((m : ℤ) * q)) s₂ = s₂ := fun q ↦ by
          rw [zpow_mul, zpow_natCast]
          exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
            (O₂.cornerPerm.pow_minimalPeriod s₂) q
        dsimp only
        rw [hz, add_comm, zpow_add, Equiv.Perm.mul_apply, hfix_zpow, zpow_natCast]
      rw [vertexBoundaryChain_vertexMk, hm0, pow_zero, schreierChain_one, map_zero]
      exact (O₁.Boundary1 R).zero_mem

/-- Contravariant preimage-sum transfer pullback $p^* : H_1(O_2; R) \to_R H_1(O_1; R)$ along an
origami covering $p : O_1 \to O_2$ with finite upstairs square set `Sq₁`. -/
noncomputable def IsCovering.homologyPullback {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] :
    O₂.Homology1 R →ₗ[R] O₁.Homology1 R :=
  O₂.homologyLift R
    ((O₁.homologyMk R).comp
      (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (O₁.Cycle1 R)
        ((O₁.chain1Pullback O₂ p R).comp (O₂.Cycle1 R).subtype)
        fun z ↦ hp.chain1Pullback_mem_cycle1 R z.2))
    fun w ↦ (O₁.homologyMk_eq_zero_iff R _).mpr (hp.chain1Pullback_boundary2_mem R w)

/-- Definitional unfolding of `IsCovering.homologyPullback`. -/
lemma IsCovering.homologyPullback_def {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] :
    hp.homologyPullback R =
      O₂.homologyLift R
        ((O₁.homologyMk R).comp
          (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (O₁.Cycle1 R)
            ((O₁.chain1Pullback O₂ p R).comp (O₂.Cycle1 R).subtype)
            fun z ↦ hp.chain1Pullback_mem_cycle1 R z.2))
        (fun w ↦ (O₁.homologyMk_eq_zero_iff R _).mpr
          (hp.chain1Pullback_boundary2_mem R w)) := rfl

/-- Evaluation of `IsCovering.homologyPullback` on a homology class `O₂.homologyMk R z`. -/
@[simp, grind =]
lemma IsCovering.homologyPullback_homologyMk {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (z : O₂.Cycle1 R) :
    hp.homologyPullback R (O₂.homologyMk R z) =
      O₁.homologyMk R ⟨O₁.chain1Pullback O₂ p R z.1, hp.chain1Pullback_mem_cycle1 R z.2⟩ := rfl

/-- Contravariant identity law $(\mathrm{id})^* = \mathrm{id}$ for `IsCovering.homologyPullback`.
-/
@[simp, grind =]
theorem IsCovering.homologyPullback_id {Sq : Type*} [Finite Sq] (O : Origami Sq)
    (R : Type*) [CommRing R] :
    (IsCovering.id O).homologyPullback R = LinearMap.id := by
  refine O.homology_hom_ext R fun z ↦ ?_
  simp only [homologyPullback_homologyMk, LinearMap.id_apply]
  congr 1
  ext ⟨s, i⟩
  exact O.chain1Pullback_apply O _root_.id R z.1 s i

/-- Contravariant composition law $(q \circ p)^* = p^* \circ q^*$ for
`IsCovering.homologyPullback`. -/
theorem IsCovering.homologyPullback_comp {Sq₁ Sq₂ Sq₃ : Type*} [Finite Sq₁] [Finite Sq₂]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {O₃ : Origami Sq₃}
    {q : Sq₂ → Sq₃} {p : Sq₁ → Sq₂} (hq : IsCovering O₂ O₃ q) (hp : IsCovering O₁ O₂ p)
    (R : Type*) [CommRing R] :
    (hq.comp hp).homologyPullback R =
      (hp.homologyPullback R).comp (hq.homologyPullback R) := by
  refine O₃.homology_hom_ext R fun z ↦ ?_
  simp only [homologyPullback_homologyMk, LinearMap.comp_apply]
  congr 1
  ext ⟨s₁, i⟩
  rw [O₁.chain1Pullback_apply O₃ (q ∘ p) R, Function.comp_apply,
    O₁.chain1Pullback_apply O₂ p R, O₂.chain1Pullback_apply O₃ q R]

/-- Chain-level adjunction $\langle p^* x, y \rangle_{O_1} = \langle x, p_* y \rangle_{O_2}$ for
the intersection pairing along a covering $p : O_1 \to O_2$ with finite `Sq₁`. -/
lemma IsCovering.chainIntersectionPairing_pullback_left {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (x : O₂.Chain1 R) (y : O₁.Chain1 R) :
    O₁.chainIntersectionPairing R (O₁.chain1Pullback O₂ p R x) y =
      O₂.chainIntersectionPairing R x (O₁.chain1Pushforward O₂ p R y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single e₁ r =>
    rcases e₁ with ⟨s₁, i⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [chain1Pushforward_single, O₁.chainIntersectionPairing_right_single_zero,
        O₂.chainIntersectionPairing_right_single_zero, chain1Pullback_apply, hp.map_σa]
    · rw [chain1Pushforward_single, O₁.chainIntersectionPairing_right_single_one,
        O₂.chainIntersectionPairing_right_single_one, chain1Pullback_apply, hp.map_σb]

/-- Projection formula (left): $\omega_{O_1}(p^*(\alpha), \beta) = \omega_{O_2}(\alpha, p_*(\beta))$
for any origami covering $p : O_1 \to O_2$ with finite upstairs square set `Sq₁`. -/
theorem IsCovering.intersectionForm_pullback_left {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (α : O₂.Homology1 R) (β : O₁.Homology1 R) :
    O₁.intersectionForm R (hp.homologyPullback R α) β =
      O₂.intersectionForm R α (hp.homologyPushforward R β) := by
  obtain ⟨z₂, rfl⟩ := O₂.surjective_homologyMk R α
  obtain ⟨z₁, rfl⟩ := O₁.surjective_homologyMk R β
  exact hp.chainIntersectionPairing_pullback_left R z₂.1 z₁.1

/-- Projection formula (right):
$\omega_{O_1}(\beta, p^*(\alpha)) = \omega_{O_2}(p_*(\beta), \alpha)$ for any origami covering
$p : O_1 \to O_2$ with finite upstairs square set `Sq₁`. -/
theorem IsCovering.intersectionForm_pullback_right {Sq₁ Sq₂ : Type*} [Finite Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (R : Type*) [CommRing R] (β : O₁.Homology1 R) (α : O₂.Homology1 R) :
    O₁.intersectionForm R β (hp.homologyPullback R α) =
      O₂.intersectionForm R (hp.homologyPushforward R β) α := by
  rw [O₁.intersectionForm_swap, hp.intersectionForm_pullback_left, O₂.intersectionForm_swap,
    neg_neg]

end CoveringPullbackAndAdjointness

section DegreeAndSymplecticCoveringSplitting

/-- Covering degree transfer operator identity: over a connected base origami $O_2$,
$p_* \circ p^* = |p^{-1}(t_0)| \cdot \mathrm{id}_{H_1(O_2; R)}$ for every square $t_0 \in
\mathrm{Sq}_2$. -/
theorem IsCovering.homologyPushforward_comp_homologyPullback
    {Sq₁ Sq₂ : Type*} [Fintype Sq₁] [DecidableEq Sq₂]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (t₀ : Sq₂) (R : Type*) [CommRing R] :
    (hp.homologyPushforward R).comp (hp.homologyPullback R) =
      Fintype.card {s₁ : Sq₁ // p s₁ = t₀} • LinearMap.id := by
  have hchain : (O₁.chain1Pushforward O₂ p R).comp (O₁.chain1Pullback O₂ p R) =
      Fintype.card {s₁ : Sq₁ // p s₁ = t₀} • LinearMap.id := by
    refine Finsupp.lhom_ext' fun ⟨s₂, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, chain1Pullback_def,
      Finsupp.linearCombination_single, map_smul, map_sum, chain1Pushforward_single,
      LinearMap.smul_apply, LinearMap.id_apply]
    have hsum : ∑ s₁ ∈ (Set.toFinite {s₁ : Sq₁ | p s₁ = s₂}).toFinset,
        Finsupp.single (p s₁, i) (1 : R) =
        ∑ s₁ ∈ (Set.toFinite {s₁ : Sq₁ | p s₁ = s₂}).toFinset, Finsupp.single (s₂, i) 1 :=
      Finset.sum_congr rfl fun s₁ hs₁ ↦ by rw [(Set.Finite.mem_toFinset _).mp hs₁]
    have hcard : (Set.toFinite {s₁ : Sq₁ | p s₁ = s₂}).toFinset.card =
        Fintype.card {s₁ : Sq₁ // p s₁ = t₀} := by
      have hfin := Set.toFinite {s₁ : Sq₁ | p s₁ = s₂}
      have hc : hfin.toFinset.card = Fintype.card {s₁ : Sq₁ // p s₁ = s₂} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset hfin).mp x.2⟩
            invFun := fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset hfin).mpr y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      exact hc.trans (Fintype.card_congr (hp.fiberEquiv hconn s₂ t₀))
    rw [hsum, Finset.sum_const, hcard, smul_comm, Finsupp.smul_single', mul_one]
  refine O₂.homology_hom_ext R fun z ↦ ?_
  simp only [LinearMap.comp_apply, homologyPullback_homologyMk, homologyPushforward_homologyMk,
    LinearMap.smul_apply, LinearMap.id_apply, ← map_nsmul]
  congr 1
  ext1
  exact LinearMap.congr_fun hchain z.1

/-- Applied covering degree transfer formula:
$p_*(p^*(\alpha)) = |p^{-1}(t_0)| \cdot \alpha$ over a connected base origami $O_2$. -/
theorem IsCovering.homologyPushforward_homologyPullback
    {Sq₁ Sq₂ : Type*} [Fintype Sq₁] [DecidableEq Sq₂]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (t₀ : Sq₂) (R : Type*) [CommRing R]
    (α : O₂.Homology1 R) :
    hp.homologyPushforward R (hp.homologyPullback R α) =
      Fintype.card {s₁ : Sq₁ // p s₁ = t₀} • α :=
  LinearMap.congr_fun (hp.homologyPushforward_comp_homologyPullback hconn t₀ R) α

/-- Scaling of the algebraic intersection form under transfer pullback:
$\omega_{O_1}(p^*(\alpha_1), p^*(\alpha_2)) = |p^{-1}(t_0)| \cdot \omega_{O_2}(\alpha_1, \alpha_2)$
over a connected base origami $O_2$. -/
theorem IsCovering.intersectionForm_pullback_pullback
    {Sq₁ Sq₂ : Type*} [Fintype Sq₁] [DecidableEq Sq₂]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (t₀ : Sq₂) (R : Type*) [CommRing R]
    (α₁ α₂ : O₂.Homology1 R) :
    O₁.intersectionForm R (hp.homologyPullback R α₁) (hp.homologyPullback R α₂) =
      Fintype.card {s₁ : Sq₁ // p s₁ = t₀} • O₂.intersectionForm R α₁ α₂ := by
  rw [hp.intersectionForm_pullback_left, hp.homologyPushforward_homologyPullback hconn t₀ R,
    map_nsmul]

private lemma IsCovering.exists_nonzero_degree_scalar {Sq₁ Sq₂ : Type*} [Finite Sq₁] [Nonempty Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (K : Type*) [Field K] [CharZero K] :
    ∃ d : K, d ≠ 0 ∧ ∀ α : O₂.Homology1 K,
      hp.homologyPushforward K (hp.homologyPullback K α) = d • α := by
  cases nonempty_fintype Sq₁
  classical
  obtain ⟨t₀⟩ := hconn.nonempty
  obtain ⟨s₀, hs₀⟩ := hp.surjective hconn t₀
  have hpos : 0 < Fintype.card {s₁ : Sq₁ // p s₁ = t₀} := Fintype.card_pos_iff.mpr ⟨⟨s₀, hs₀⟩⟩
  refine ⟨((Fintype.card {s₁ : Sq₁ // p s₁ = t₀} : ℕ) : K),
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos), fun α ↦ ?_⟩
  rw [hp.homologyPushforward_homologyPullback hconn t₀ K, Nat.cast_smul_eq_nsmul K]

/-- Over a characteristic-zero field $K$, for any covering $p : O_1 \to O_2$ from a nonempty finite
origami $O_1$ to a connected origami $O_2$, `hp.homologyPullback K` is injective. -/
theorem IsCovering.injective_homologyPullback {Sq₁ Sq₂ : Type*} [Finite Sq₁] [Nonempty Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (hp.homologyPullback K) := by
  obtain ⟨d, hd_ne, hd⟩ := hp.exists_nonzero_degree_scalar hconn K
  intro α₁ α₂ heq
  have hp_eq := congrArg (hp.homologyPushforward K) heq
  rw [hd α₁, hd α₂] at hp_eq
  exact smul_right_injective (O₂.Homology1 K) hd_ne hp_eq

/-- Over a characteristic-zero field $K$, for any covering $p : O_1 \to O_2$ from a nonempty finite
origami $O_1$ to a connected origami $O_2$, `hp.homologyPushforward K` is surjective. -/
theorem IsCovering.surjective_homologyPushforward {Sq₁ Sq₂ : Type*} [Finite Sq₁] [Nonempty Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (K : Type*) [Field K] [CharZero K] :
    Function.Surjective (hp.homologyPushforward K) := by
  obtain ⟨d, hd_ne, hd⟩ := hp.exists_nonzero_degree_scalar hconn K
  exact fun α ↦ ⟨d⁻¹ • hp.homologyPullback K α, by rw [map_smul, hd α, inv_smul_smul₀ hd_ne]⟩

/-- Over a characteristic-zero field $K$, for any covering $p : O_1 \to O_2$ from a nonempty finite
origami $O_1$ to a connected origami $O_2$, $\mathrm{im}(p^*)$ and $\ker(p_*)$ are complementary
submodules of $H_1(O_1; K)$. -/
theorem IsCovering.isCompl_range_homologyPullback_ker_homologyPushforward
    {Sq₁ Sq₂ : Type*} [Finite Sq₁] [Nonempty Sq₁]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (hconn : O₂.IsConnected) (K : Type*) [Field K] [CharZero K] :
    IsCompl (LinearMap.range (hp.homologyPullback K))
      (LinearMap.ker (hp.homologyPushforward K)) := by
  obtain ⟨d, hd_ne, hd⟩ := hp.exists_nonzero_degree_scalar hconn K
  refine ⟨Submodule.disjoint_def.mpr ?_, Submodule.codisjoint_iff_exists_add_eq.mpr ?_⟩
  · rintro x ⟨α, rfl⟩ hx_ker
    rw [LinearMap.mem_ker, hd α] at hx_ker
    rw [(smul_eq_zero.mp hx_ker).resolve_left hd_ne, map_zero]
  · intro x
    let u := d⁻¹ • hp.homologyPullback K (hp.homologyPushforward K x)
    refine ⟨u, x - u, ⟨d⁻¹ • hp.homologyPushforward K x, map_smul _ _ _⟩, ?_, add_sub_cancel u x⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, hd _, inv_smul_smul₀ hd_ne, sub_self]

/-- Over any field $K$, for a covering $p : O_1 \to O_2$ from a finite origami $O_1$ to a finite
origami $O_2$, the $\omega_{O_1}$-orthogonal complement of $\mathrm{im}(p^*)$ equals $\ker(p_*)$.
-/
theorem IsCovering.orthogonal_range_homologyPullback {Sq₁ Sq₂ : Type*} [Finite Sq₁] [Finite Sq₂]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (K : Type*) [Field K] :
    (O₁.intersectionForm K).orthogonal (LinearMap.range (hp.homologyPullback K)) =
      LinearMap.ker (hp.homologyPushforward K) := by
  ext β
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
  constructor
  · intro h
    refine O₂.separatingRight_intersectionForm K _ fun α ↦ ?_
    rw [← hp.intersectionForm_pullback_left K α β]
    exact h _ ⟨α, rfl⟩
  · rintro h _ ⟨α, rfl⟩
    rw [hp.intersectionForm_pullback_left K α β, h, map_zero]

/-- Over any field $K$, for a covering $p : O_1 \to O_2$ between finite origamis, the
$\omega_{O_1}$-orthogonal complement of $\ker(p_*)$ equals $\mathrm{im}(p^*)$. -/
theorem IsCovering.orthogonal_ker_homologyPushforward
    {Sq₁ Sq₂ : Type*} [Finite Sq₁] [Finite Sq₂]
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (K : Type*) [Field K] :
    (O₁.intersectionForm K).orthogonal (LinearMap.ker (hp.homologyPushforward K)) =
      LinearMap.range (hp.homologyPullback K) := by
  rw [← hp.orthogonal_range_homologyPullback K]
  exact LinearMap.BilinForm.orthogonal_orthogonal (O₁.nondegenerate_intersectionForm K)
    (O₁.isAlt_intersectionForm K).isRefl _

end DegreeAndSymplecticCoveringSplitting

section TorusHolonomyAndSplitting

/-- Chain-level torus holonomy functional $C_1(O; R) \to_R (\mathrm{Fin}\,2 \to R)$ summing
horizontal edge coefficients in coordinate $0$ and vertical edge coefficients in coordinate $1$. -/
noncomputable def chain1Holonomy {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Chain1 R →ₗ[R] (Fin 2 → R) :=
  Finsupp.linearCombination R fun e i ↦ if e.2 = i then (1 : R) else 0

/-- Definitional unfolding of `Origami.chain1Holonomy`. -/
lemma chain1Holonomy_def {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.chain1Holonomy R =
      Finsupp.linearCombination R fun e i ↦ if e.2 = i then (1 : R) else 0 := rfl

/-- Evaluation of `Origami.chain1Holonomy` on a single edge $1$-chain `Finsupp.single (s, i) r`. -/
@[simp, grind =]
lemma chain1Holonomy_single {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (s : Sq) (i j : Fin 2) (r : R) :
    O.chain1Holonomy R (Finsupp.single (s, i) r) j = if i = j then r else 0 := by
  simp [chain1Holonomy_def]

/-- Coordinate identification of `Origami.chain1Holonomy` with pushforward along
`unitProjection Sq`. -/
lemma chain1Holonomy_eq_unitProjection_pushforward {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (x : O.Chain1 R) (i : Fin 2) :
    O.chain1Holonomy R x i =
      O.chain1Pushforward trivial (unitProjection Sq) R x ((), i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single e r =>
    rcases e with ⟨s, j⟩
    simp [Finsupp.single_apply]

/-- `Origami.chain1Holonomy` vanishes on every cellular $1$-boundary `O.boundary2 R w`. -/
lemma chain1Holonomy_boundary2 {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (w : O.Chain2 R) :
    O.chain1Holonomy R (O.boundary2 R w) = 0 := by
  ext i
  rw [O.chain1Holonomy_eq_unitProjection_pushforward]
  rcases (isCovering_unitProjection O).chain1Pushforward_boundary2_mem R w with ⟨w₀, hw₀⟩
  rw [← hw₀, boundary2_trivial, LinearMap.zero_apply, Finsupp.zero_apply, Pi.zero_apply]

/-- Torus holonomy map $\mathrm{hol}_O : H_1(O; R) \to_R (\mathrm{Fin}\,2 \to R)$ sending a
homology class $[x]$ to $(\sum_s x(s, 0), \sum_s x(s, 1))$. -/
noncomputable def holonomyMap {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Homology1 R →ₗ[R] (Fin 2 → R) :=
  O.homologyLift R ((O.chain1Holonomy R).comp (O.Cycle1 R).subtype)
    fun w ↦ O.chain1Holonomy_boundary2 R w

/-- Definitional unfolding of `Origami.holonomyMap`. -/
lemma holonomyMap_def {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.holonomyMap R =
      O.homologyLift R ((O.chain1Holonomy R).comp (O.Cycle1 R).subtype)
        (fun w ↦ O.chain1Holonomy_boundary2 R w) := rfl

/-- Evaluation of `Origami.holonomyMap` on a homology class `O.homologyMk R z`. -/
@[simp, grind =]
lemma holonomyMap_homologyMk {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (z : O.Cycle1 R) :
    O.holonomyMap R (O.homologyMk R z) = O.chain1Holonomy R z.1 := rfl

/-- Explicit finite-sum formula for `O.holonomyMap R` on a finite square set `Sq`. -/
theorem holonomyMap_homologyMk_apply_fintype {Sq : Type*} [Fintype Sq] (O : Origami Sq)
    (R : Type*) [CommRing R] (z : O.Cycle1 R) (i : Fin 2) :
    O.holonomyMap R (O.homologyMk R z) i = ∑ s : Sq, z.1 (s, i) := by
  rw [holonomyMap_homologyMk]
  conv_lhs => rw [← Finsupp.univ_sum_single z.1]
  rw [map_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.sum_univ_two, chain1Holonomy_single, chain1Holonomy_single]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp

/-- `O.holonomyMap R` coincides with homological pushforward along `unitProjection Sq` followed by
`homology1TrivialEquiv R`. -/
theorem holonomyMap_eq_trivialEquiv_comp_pushforward {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] :
    O.holonomyMap R =
      (homology1TrivialEquiv R).toLinearMap.comp
        ((isCovering_unitProjection O).homologyPushforward R) := by
  refine O.homology_hom_ext R fun z ↦ ?_
  ext i
  simp only [holonomyMap_homologyMk, LinearMap.comp_apply,
    IsCovering.homologyPushforward_homologyMk, LinearEquiv.coe_coe,
    homology1TrivialEquiv_homologyMk]
  exact O.chain1Holonomy_eq_unitProjection_pushforward R z.1 i

/-- Zero-holonomy submodule $H_1^{(0)}(O; R) := \ker(\mathrm{hol}_O) \le H_1(O; R)$. -/
noncomputable def zeroHolonomySubmodule {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] : Submodule R (O.Homology1 R) :=
  LinearMap.ker (O.holonomyMap R)

/-- Definitional unfolding of `Origami.zeroHolonomySubmodule`. -/
lemma zeroHolonomySubmodule_def {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.zeroHolonomySubmodule R = LinearMap.ker (O.holonomyMap R) := rfl

/-- Membership characterization for `Origami.zeroHolonomySubmodule`. -/
@[simp, grind =]
lemma mem_zeroHolonomySubmodule_iff {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (α : O.Homology1 R) :
    α ∈ O.zeroHolonomySubmodule R ↔ O.holonomyMap R α = 0 := Iff.rfl

/-- `O.zeroHolonomySubmodule R` coincides with the kernel of pushforward along `unitProjection Sq`.
-/
theorem zeroHolonomySubmodule_eq_ker_unitPushforward {Sq : Type*} (O : Origami Sq)
    (R : Type*) [CommRing R] :
    O.zeroHolonomySubmodule R =
      LinearMap.ker ((isCovering_unitProjection O).homologyPushforward R) := by
  ext α
  rw [mem_zeroHolonomySubmodule_iff, O.holonomyMap_eq_trivialEquiv_comp_pushforward,
    LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact ⟨fun h ↦ (homology1TrivialEquiv R).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Standard holonomy submodule $H_1^{\mathrm{st}}(O; R) := \mathrm{im}(\pi_O^*) \le H_1(O; R)$
pulled back along `unitProjection Sq` for a finite origami $O$. -/
noncomputable def stdHolonomySubmodule {Sq : Type*} [Finite Sq] (O : Origami Sq) (R : Type*)
    [CommRing R] : Submodule R (O.Homology1 R) :=
  LinearMap.range ((isCovering_unitProjection O).homologyPullback R)

/-- Definitional unfolding of `Origami.stdHolonomySubmodule`. -/
lemma stdHolonomySubmodule_def {Sq : Type*} [Finite Sq] (O : Origami Sq) (R : Type*)
    [CommRing R] :
    O.stdHolonomySubmodule R =
      LinearMap.range ((isCovering_unitProjection O).homologyPullback R) := rfl

/-- Membership characterization for `Origami.stdHolonomySubmodule`. -/
@[simp, grind =]
lemma mem_stdHolonomySubmodule_iff {Sq : Type*} [Finite Sq] (O : Origami Sq) (R : Type*)
    [CommRing R] (α : O.Homology1 R) :
    α ∈ O.stdHolonomySubmodule R ↔
      ∃ β : trivial.Homology1 R, (isCovering_unitProjection O).homologyPullback R β = α := Iff.rfl

/-- Over any commutative ring $R$ on a finite square set `Sq`, $H_1^{\mathrm{st}}(O; R)$ and
$H_1^{(0)}(O; R)$ are $\omega_O$-orthogonal: $\omega_O(\alpha, \beta) = 0$ for all
$\alpha \in H_1^{\mathrm{st}}(O; R)$ and $\beta \in H_1^{(0)}(O; R)$. -/
theorem intersectionForm_eq_zero_of_mem_stdHolonomy_of_mem_zeroHolonomy
    {Sq : Type*} [Finite Sq] (O : Origami Sq) (R : Type*) [CommRing R]
    {α β : O.Homology1 R} (hα : α ∈ O.stdHolonomySubmodule R)
    (hβ : β ∈ O.zeroHolonomySubmodule R) :
    O.intersectionForm R α β = 0 := by
  rcases hα with ⟨γ, rfl⟩
  rw [O.zeroHolonomySubmodule_eq_ker_unitPushforward R, LinearMap.mem_ker] at hβ
  rw [(isCovering_unitProjection O).intersectionForm_pullback_left R, hβ, map_zero]

/-- Over a characteristic-zero field $K$, $H_1^{\mathrm{st}}(O; K)$ and $H_1^{(0)}(O; K)$ are
complementary subspaces of $H_1(O; K)$ for any nonempty finite origami $O$. -/
theorem isCompl_stdHolonomySubmodule_zeroHolonomySubmodule {Sq : Type*} [Finite Sq] [Nonempty Sq]
    (O : Origami Sq) (K : Type*) [Field K] [CharZero K] :
    IsCompl (O.stdHolonomySubmodule K) (O.zeroHolonomySubmodule K) := by
  rw [stdHolonomySubmodule_def, O.zeroHolonomySubmodule_eq_ker_unitPushforward]
  exact (isCovering_unitProjection O).isCompl_range_homologyPullback_ker_homologyPushforward
    isConnected_trivial K

/-- Symplectic orthogonality $(H_1^{\mathrm{st}}(O; K))^\perp = H_1^{(0)}(O; K)$ over any field $K$
for a finite origami $O$. -/
theorem orthogonal_stdHolonomySubmodule {Sq : Type*} [Finite Sq] (O : Origami Sq) (K : Type*)
    [Field K] :
    (O.intersectionForm K).orthogonal (O.stdHolonomySubmodule K) = O.zeroHolonomySubmodule K := by
  rw [stdHolonomySubmodule_def, O.zeroHolonomySubmodule_eq_ker_unitPushforward]
  exact (isCovering_unitProjection O).orthogonal_range_homologyPullback K

/-- Symplectic orthogonality $(H_1^{(0)}(O; K))^\perp = H_1^{\mathrm{st}}(O; K)$ over any field $K$
for a finite origami $O$. -/
theorem orthogonal_zeroHolonomySubmodule {Sq : Type*} [Finite Sq]
    (O : Origami Sq) (K : Type*) [Field K] :
    (O.intersectionForm K).orthogonal (O.zeroHolonomySubmodule K) = O.stdHolonomySubmodule K := by
  rw [stdHolonomySubmodule_def, O.zeroHolonomySubmodule_eq_ker_unitPushforward]
  exact (isCovering_unitProjection O).orthogonal_ker_homologyPushforward K

/-- Over a characteristic-zero field $K$, $\dim_K H_1^{\mathrm{st}}(O; K) = 2$ for any nonempty
finite origami $O$. -/
theorem finrank_stdHolonomySubmodule {Sq : Type*} [Finite Sq] [Nonempty Sq]
    (O : Origami Sq) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (O.stdHolonomySubmodule K) = 2 := by
  rw [stdHolonomySubmodule_def,
    LinearMap.finrank_range_of_inj
      ((isCovering_unitProjection O).injective_homologyPullback isConnected_trivial K),
    finrank_homology1_trivial]

/-- Over a characteristic-zero field $K$, $\dim_K H_1^{(0)}(O; K) = 2 g(O) - 2$ for any connected
finite origami $O$. -/
theorem finrank_zeroHolonomySubmodule {Sq : Type*} [Fintype Sq] {O : Origami Sq} (K : Type*)
    [Field K] [CharZero K] (hconn : O.IsConnected) :
    Module.finrank K (O.zeroHolonomySubmodule K) = 2 * O.genus - 2 := by
  have : Nonempty Sq := hconn.nonempty
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (O.stdHolonomySubmodule K) (O.zeroHolonomySubmodule K)
  have hc := O.isCompl_stdHolonomySubmodule_zeroHolonomySubmodule K
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    O.finrank_stdHolonomySubmodule K, O.finrank_homology1 K hconn] at hsum
  omega

/-- The restriction of `O.intersectionForm R` to `O.zeroHolonomySubmodule R` is alternating over
every commutative ring $R$. -/
theorem isAlt_restrict_zeroHolonomySubmodule {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] :
    ((O.intersectionForm R).restrict (O.zeroHolonomySubmodule R)).IsAlt :=
  fun x ↦ O.isAlt_intersectionForm R x.1

/-- Over a characteristic-zero field $K$, the restriction of `O.intersectionForm K` to
`O.zeroHolonomySubmodule K` is nondegenerate (`LinearMap.BilinForm.Nondegenerate`) for any nonempty
finite origami $O$. -/
theorem nondegenerate_restrict_zeroHolonomySubmodule {Sq : Type*} [Finite Sq] [Nonempty Sq]
    (O : Origami Sq) (K : Type*) [Field K] [CharZero K] :
    ((O.intersectionForm K).restrict (O.zeroHolonomySubmodule K)).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal (O.intersectionForm K)
    (O.isAlt_intersectionForm K).isRefl ?_
  rw [O.orthogonal_zeroHolonomySubmodule K]
  exact (O.isCompl_stdHolonomySubmodule_zeroHolonomySubmodule K).symm.disjoint

/-- Left separation (`LinearMap.SeparatingLeft`) of `O.intersectionForm K` restricted to
`O.zeroHolonomySubmodule K` over a characteristic-zero field $K$. -/
theorem separatingLeft_restrict_zeroHolonomySubmodule {Sq : Type*} [Finite Sq] [Nonempty Sq]
    (O : Origami Sq) (K : Type*) [Field K] [CharZero K] :
    ((O.intersectionForm K).restrict (O.zeroHolonomySubmodule K)).SeparatingLeft :=
  (O.nondegenerate_restrict_zeroHolonomySubmodule K).1

/-- Right separation (`LinearMap.SeparatingRight`) of `O.intersectionForm K` restricted to
`O.zeroHolonomySubmodule K` over a characteristic-zero field $K$. -/
theorem separatingRight_restrict_zeroHolonomySubmodule {Sq : Type*} [Finite Sq] [Nonempty Sq]
    (O : Origami Sq) (K : Type*) [Field K] [CharZero K] :
    ((O.intersectionForm K).restrict (O.zeroHolonomySubmodule K)).SeparatingRight :=
  (O.nondegenerate_restrict_zeroHolonomySubmodule K).2

end TorusHolonomyAndSplitting

end Origami

end Dynamics
