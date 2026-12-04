module

public import PaperLib.RingTheory.Almost.Flat

/-!
# General Almost Projective Modules and Closure Properties

This module defines general (not necessarily finitely generated) almost projective modules over a
basic setup $S = (V, \mathfrak{m})$, develops universe-polymorphic approximate lifting and cokernel
characterizations, establishes specializations (projective modules, almost zero modules, zero and
classical setups) and closure properties (retracts, almost isomorphisms, linear equivalences,
products, arbitrary direct sums, `Finsupp`, tensor products, and scalar base change), and proves
that every almost projective module is almost flat.

## Main declarations

* `TauCeti.Almost.BasicSetup.IsAlmostProjective`,
  `TauCeti.Almost.BasicSetup.isAlmostProjective_def`,
  `TauCeti.Almost.BasicSetup.isAlmostProjective_iff`: approximate lifting against surjections up to
  every scalar $\varepsilon \in \mathfrak{m}$.
* `TauCeti.Almost.BasicSetup.IsAlmostProjective.exists_comp_eq_smul`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.exists_comp_eq_smul_of_isAlmostZero_quotient`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.isAlmostZero_quotient_llcomp`,
  `TauCeti.Almost.BasicSetup.isAlmostProjective_iff_forall_surjective_isAlmostZero_quotient`,
  `TauCeti.Almost.BasicSetup.isAlmostProjective_iff_forall_isAlmostZero_quotient`:
  universe-polymorphic lifting and Hom-cokernel characterizations.
* `TauCeti.Almost.BasicSetup.isAlmostProjective_of_projective`,
  `TauCeti.Almost.BasicSetup.IsAlmostZero.isAlmostProjective`,
  `TauCeti.Almost.BasicSetup.isAlmostProjective_zero`,
  `TauCeti.Almost.BasicSetup.isAlmostProjective_classical_iff`: specializations.
* `TauCeti.Almost.BasicSetup.IsAlmostProjective.of_forall_exists_comp_eq_smul_id`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.of_retract`,
  `TauCeti.Almost.BasicSetup.IsAlmostIso.isAlmostProjective_iff`,
  `LinearEquiv.isAlmostProjective_iff`, `TauCeti.Almost.BasicSetup.IsAlmostProjective.prod`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.directSum`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.finsupp`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.tensorProduct`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.baseChange`: closure and invariance properties.
* `TauCeti.Almost.BasicSetup.IsAlmostProjective.isAlmostZero_ker_rTensor`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.isAlmostFlat`,
  `TauCeti.Almost.BasicSetup.IsAlmostProjective.flat_tilde_tensor`: every almost projective module
  is almost flat and has flat firmification.
-/

public section

open TensorProduct
open scoped DirectSum

namespace TauCeti.Almost.BasicSetup

universe u v w₁ w₂

section General

variable {V : Type u} [CommRing V]

/-- A $V$-module $P$ in universe $v$ is *almost projective* over a basic setup
$S = (V, \mathfrak{m})$
if for all $V$-modules $M, N$ in universe $\max(u, v)$, every surjective $V$-linear map
$p : M \twoheadrightarrow N$, every $V$-linear map $f : P \to N$, and every
$\varepsilon \in \mathfrak{m}$, there exists a $V$-linear map $g : P \to M$ such that
$p \circ g = \varepsilon \cdot f$. -/
def IsAlmostProjective (S : BasicSetup V) (P : Type v) [AddCommGroup P] [_root_.Module V P] :
    Prop :=
  ∀ ⦃M N : Type (max u v)⦄ [AddCommGroup M] [_root_.Module V M] [AddCommGroup N] [_root_.Module V N]
    (p : M →ₗ[V] N), Function.Surjective p →
    ∀ (f : P →ₗ[V] N), ∀ ε ∈ S.ideal, ∃ g : P →ₗ[V] M, p ∘ₗ g = ε • f

/-- Definitional equality for `BasicSetup.IsAlmostProjective`. -/
theorem isAlmostProjective_def (S : BasicSetup V) (P : Type v) [AddCommGroup P]
    [_root_.Module V P] :
    S.IsAlmostProjective P =
      ∀ ⦃M N : Type (max u v)⦄ [AddCommGroup M] [_root_.Module V M]
        [AddCommGroup N] [_root_.Module V N] (p : M →ₗ[V] N), Function.Surjective p →
        ∀ (f : P →ₗ[V] N), ∀ ε ∈ S.ideal, ∃ g : P →ₗ[V] M, p ∘ₗ g = ε • f :=
  (rfl)

/-- Unfolding equivalence for `BasicSetup.IsAlmostProjective`. -/
@[grind =]
theorem isAlmostProjective_iff {S : BasicSetup V} {P : Type v} [AddCommGroup P]
    [_root_.Module V P] :
    S.IsAlmostProjective P ↔
      ∀ ⦃M N : Type (max u v)⦄ [AddCommGroup M] [_root_.Module V M]
        [AddCommGroup N] [_root_.Module V N] (p : M →ₗ[V] N), Function.Surjective p →
        ∀ (f : P →ₗ[V] N), ∀ ε ∈ S.ideal, ∃ g : P →ₗ[V] M, p ∘ₗ g = ε • f :=
  Iff.rfl

/-- Universe-polymorphic approximate lifting for almost projective modules: if $P$ is almost
projective over $S$, then approximate lifting holds against surjective $V$-linear maps $p : M \to N$
for $V$-modules $M, N$ in arbitrary universes $w_1, w_2$. -/
theorem IsAlmostProjective.exists_comp_eq_smul {S : BasicSetup V} {P : Type v}
    [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P)
    {M : Type w₁} {N : Type w₂} [AddCommGroup M] [_root_.Module V M]
    [AddCommGroup N] [_root_.Module V N]
    (p : M →ₗ[V] N) (hp : Function.Surjective p) (f : P →ₗ[V] N) {ε : V} (hε : ε ∈ S.ideal) :
    ∃ g : P →ₗ[V] M, p ∘ₗ g = ε • f := by
  let s : P → M := fun x ↦ (hp (f x)).choose
  have hs (x : P) : p (s x) = f x := (hp (f x)).choose_spec
  let F : Type (max u v) := ULift.{u} P →₀ V
  let π : F →ₗ[V] M := Finsupp.linearCombination V (fun i : ULift.{u} P ↦ s i.down)
  let N₀ : Type (max u v) := ULift.{u} (P ⧸ LinearMap.ker f)
  let eN : N₀ ≃ₗ[V] P ⧸ LinearMap.ker f := ULift.moduleEquiv
  let iN : N₀ →ₗ[V] N := (LinearMap.ker f).liftQ f le_rfl ∘ₗ eN.toLinearMap
  let f₀ : P →ₗ[V] N₀ := eN.symm.toLinearMap ∘ₗ (LinearMap.ker f).mkQ
  have hf₀ : iN ∘ₗ f₀ = f := by ext x; simp [iN, f₀]
  let p₀ : F →ₗ[V] N₀ := Finsupp.linearCombination V (fun i : ULift.{u} P ↦ f₀ i.down)
  have hip : iN ∘ₗ p₀ = p ∘ₗ π := by
    ext ⟨x⟩; simp [p₀, π, hs, ← LinearMap.comp_apply, hf₀]
  have hp₀_surj : Function.Surjective p₀ := by
    rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨Finsupp.single ⟨x⟩ 1, ?_⟩
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  obtain ⟨g₀, hg₀⟩ := hP p₀ hp₀_surj f₀ ε hε
  exact ⟨π ∘ₗ g₀, by rw [← LinearMap.comp_assoc, ← hip, LinearMap.comp_assoc, hg₀,
    LinearMap.comp_smul, hf₀]⟩

private theorem IsAlmostZero.smul_mem_of_quotient {S : BasicSetup V} {M : Type w₁}
    [AddCommGroup M] [_root_.Module V M] {p : Submodule V M} (h : S.IsAlmostZero (M ⧸ p))
    {ε : V} (hε : ε ∈ S.ideal) (x : M) : ε • x ∈ p :=
  (_root_.Module.isTorsionBySet_quotient_iff _ _).mp (isAlmostZero_iff_isTorsionBySet.mp h) x ε hε

private theorem isAlmostZero_quotient_range_of_surjective {S : BasicSetup V}
    {M : Type w₁} {N : Type w₂} [AddCommGroup M] [_root_.Module V M]
    [AddCommGroup N] [_root_.Module V N] {p : M →ₗ[V] N} (hp : Function.Surjective p) :
    S.IsAlmostZero (N ⧸ LinearMap.range p) :=
  have : Subsingleton (N ⧸ LinearMap.range p) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hp)
  S.isAlmostZero_of_subsingleton

private theorem IsAlmostProjective.exists_comp_eq_mul_smul_of_mem_range {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P)
    {M : Type w₁} {N : Type w₂} [AddCommGroup M] [_root_.Module V M]
    [AddCommGroup N] [_root_.Module V N]
    (q : M →ₗ[V] N) (f : P →ₗ[V] N) {a b : V} (hb : b ∈ S.ideal)
    (hmem : ∀ x : P, (a • f) x ∈ LinearMap.range q) :
    ∃ g : P →ₗ[V] M, q ∘ₗ g = (a * b) • f := by
  obtain ⟨g, hg⟩ := hP.exists_comp_eq_smul q.rangeRestrict q.surjective_rangeRestrict
    ((a • f).codRestrict (LinearMap.range q) hmem) hb
  exact ⟨g, LinearMap.ext fun x ↦ by
    simpa [mul_smul, smul_comm a b] using congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

/-- An almost projective module lifts $V$-linear maps up to $\mathfrak{m}$ along any $V$-linear map
$q : M \to N$ (in arbitrary universes) whose cokernel $N / \mathrm{im}(q)$ is almost zero. -/
theorem IsAlmostProjective.exists_comp_eq_smul_of_isAlmostZero_quotient {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P)
    {M : Type w₁} {N : Type w₂} [AddCommGroup M] [_root_.Module V M]
    [AddCommGroup N] [_root_.Module V N]
    (q : M →ₗ[V] N) (hq : S.IsAlmostZero (N ⧸ LinearMap.range q))
    (f : P →ₗ[V] N) {ε : V} (hε : ε ∈ S.ideal) :
    ∃ g : P →ₗ[V] M, q ∘ₗ g = ε • f := by
  refine S.mul_induction_on hε (fun a ha b hb ↦ ?_) fun x y ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
    ⟨g₁ + g₂, by rw [LinearMap.comp_add, hg₁, hg₂, add_smul]⟩
  exact hP.exists_comp_eq_mul_smul_of_mem_range q f hb fun x ↦ hq.smul_mem_of_quotient ha (f x)

/-- If $P$ is almost projective and $q : M \to N$ has almost zero cokernel, then postcomposition
with $q$ on $\mathrm{Hom}_V(P, -)$ has almost zero cokernel. -/
theorem IsAlmostProjective.isAlmostZero_quotient_llcomp {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P)
    {M : Type w₁} {N : Type w₂} [AddCommGroup M] [_root_.Module V M]
    [AddCommGroup N] [_root_.Module V N]
    (q : M →ₗ[V] N) (hq : S.IsAlmostZero (N ⧸ LinearMap.range q)) :
    S.IsAlmostZero ((P →ₗ[V] N) ⧸
      LinearMap.range (LinearMap.llcomp V P M N q : (P →ₗ[V] M) →ₗ[V] (P →ₗ[V] N))) := by
  refine isAlmostZero_iff.mpr fun ε hε y ↦ ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact hP.exists_comp_eq_smul_of_isAlmostZero_quotient q hq f hε

/-- Universe-polymorphic characterization of almost projectivity via almost vanishing of the
cokernel of postcomposition $\mathrm{Hom}_V(P, M) \to \mathrm{Hom}_V(P, N)$ along surjections. -/
theorem isAlmostProjective_iff_forall_surjective_isAlmostZero_quotient {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] :
    S.IsAlmostProjective P ↔
      ∀ ⦃M N : Type (max u v)⦄ [AddCommGroup M] [_root_.Module V M]
        [AddCommGroup N] [_root_.Module V N] (p : M →ₗ[V] N), Function.Surjective p →
        S.IsAlmostZero ((P →ₗ[V] N) ⧸
          LinearMap.range (LinearMap.llcomp V P M N p : (P →ₗ[V] M) →ₗ[V] (P →ₗ[V] N))) :=
  ⟨fun hP _ _ _ _ _ _ p hp ↦
      hP.isAlmostZero_quotient_llcomp p (isAlmostZero_quotient_range_of_surjective hp),
    fun h _ _ _ _ _ _ p hp f _ hε ↦ (h p hp).smul_mem_of_quotient hε f⟩

/-- Universe-polymorphic characterization of almost projectivity via approximate lifting along
$V$-linear maps with almost zero cokernel. -/
theorem isAlmostProjective_iff_forall_isAlmostZero_quotient {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] :
    S.IsAlmostProjective P ↔
      ∀ ⦃M N : Type (max u v)⦄ [AddCommGroup M] [_root_.Module V M]
        [AddCommGroup N] [_root_.Module V N] (q : M →ₗ[V] N),
        S.IsAlmostZero (N ⧸ LinearMap.range q) →
        ∀ (f : P →ₗ[V] N), ∀ ε ∈ S.ideal, ∃ g : P →ₗ[V] M, q ∘ₗ g = ε • f :=
  ⟨fun hP _ _ _ _ _ _ q hq f _ hε ↦
      hP.exists_comp_eq_smul_of_isAlmostZero_quotient q hq f hε,
    fun h _ _ _ _ _ _ p hp f ε hε ↦ h p (isAlmostZero_quotient_range_of_surjective hp) f ε hε⟩

/-! ### Specializations and closure properties of `IsAlmostProjective` -/

/-- Every projective $V$-module is almost projective over every basic setup $S$. -/
theorem isAlmostProjective_of_projective (S : BasicSetup V) (P : Type v) [AddCommGroup P]
    [_root_.Module V P] [_root_.Module.Projective V P] : S.IsAlmostProjective P := by
  intro M N _ _ _ _ p hp f ε _
  obtain ⟨g, hg⟩ := _root_.Module.projective_lifting_property p f hp
  exact ⟨ε • g, by rw [LinearMap.comp_smul, hg]⟩

/-- Every almost zero $V$-module is almost projective over $S$. -/
theorem IsAlmostZero.isAlmostProjective {S : BasicSetup V} {P : Type v} [AddCommGroup P]
    [_root_.Module V P] (hP : S.IsAlmostZero P) : S.IsAlmostProjective P := by
  intro M N _ _ _ _ _ _ f ε hε
  refine ⟨0, LinearMap.ext fun x ↦ ?_⟩
  rw [LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.smul_apply, ← map_smul,
    hP.smul_eq_zero hε x, map_zero]

/-- Over the zero setup $(V, 0)$, every $V$-module is almost projective. -/
@[simp]
theorem isAlmostProjective_zero (P : Type v) [AddCommGroup P] [_root_.Module V P] :
    (zero V).IsAlmostProjective P :=
  isAlmostZero_zero.isAlmostProjective

/-- Over the classical setup $(V, V)$, almost projectivity coincides with projectivity over $V$. -/
@[simp]
theorem isAlmostProjective_classical_iff {P : Type v} [AddCommGroup P] [_root_.Module V P] :
    (classical V).IsAlmostProjective P ↔ _root_.Module.Projective V P := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isAlmostProjective_of_projective (classical V) P⟩
  let F := P →₀ V
  let π : F →ₗ[V] P := Finsupp.linearCombination V id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective V P
  obtain ⟨g, hg⟩ := h.exists_comp_eq_smul π hπ LinearMap.id (ε := 1) (by simp)
  rw [one_smul] at hg
  exact _root_.Module.Projective.of_split g π hg

/-- Almost projectivity descends from $P_1$ to $P_2$ whenever every $\delta \cdot \mathrm{id}_{P_2}$
($\delta \in \mathfrak{m}$) factors linearly through $P_1$. -/
theorem IsAlmostProjective.of_forall_exists_comp_eq_smul_id {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂] (hP₁ : S.IsAlmostProjective P₁)
    (hfac : ∀ δ ∈ S.ideal, ∃ (r : P₁ →ₗ[V] P₂) (s : P₂ →ₗ[V] P₁), r ∘ₗ s = δ • LinearMap.id) :
    S.IsAlmostProjective P₂ := by
  intro M N _ _ _ _ p hp f ε hε
  refine S.mul_induction_on hε (fun a ha b hb ↦ ?_) fun x y ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
    ⟨g₁ + g₂, by rw [LinearMap.comp_add, hg₁, hg₂, add_smul]⟩
  obtain ⟨r, s, hrs⟩ := hfac a ha
  obtain ⟨g₀, hg₀⟩ := hP₁.exists_comp_eq_smul p hp (f ∘ₗ r) hb
  refine ⟨g₀ ∘ₗ s, ?_⟩
  calc p ∘ₗ (g₀ ∘ₗ s) = (p ∘ₗ g₀) ∘ₗ s := by rw [LinearMap.comp_assoc]
    _ = b • (f ∘ₗ (r ∘ₗ s)) := by rw [hg₀, LinearMap.smul_comp, LinearMap.comp_assoc]
    _ = (a * b) • f := by rw [hrs, LinearMap.comp_smul, LinearMap.comp_id, mul_comm, mul_smul]

/-- Almost projectivity is preserved by linear retracts: if $r \circ s = \mathrm{id}_Q$ and $P$ is
almost projective, then $Q$ is almost projective. -/
theorem IsAlmostProjective.of_retract {S : BasicSetup V}
    {P : Type v} {Q : Type w₁} [AddCommGroup P] [_root_.Module V P]
    [AddCommGroup Q] [_root_.Module V Q] (hP : S.IsAlmostProjective P)
    {s : Q →ₗ[V] P} {r : P →ₗ[V] Q} (hrs : r ∘ₗ s = LinearMap.id) :
    S.IsAlmostProjective Q :=
  hP.of_forall_exists_comp_eq_smul_id fun δ _ ↦ ⟨δ • r, s, by rw [LinearMap.smul_comp, hrs]⟩

/-- Almost projectivity is invariant under almost isomorphisms. -/
theorem IsAlmostIso.isAlmostProjective_iff {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂] {f : P₁ →ₗ[V] P₂} (hf : S.IsAlmostIso f) :
    S.IsAlmostProjective P₁ ↔ S.IsAlmostProjective P₂ :=
  ⟨fun h ↦ h.of_forall_exists_comp_eq_smul_id fun _ hδ ↦
      let ⟨g, hfg, _⟩ := hf.exists_comp_eq_smul_id hδ
      ⟨f, g, hfg⟩,
    fun h ↦ h.of_forall_exists_comp_eq_smul_id fun _ hδ ↦
      let ⟨g, _, hgf⟩ := hf.exists_comp_eq_smul_id hδ
      ⟨g, f, hgf⟩⟩

/-- Almost projectivity is invariant under $V$-linear equivalences. -/
theorem _root_.LinearEquiv.isAlmostProjective_iff {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂] (e : P₁ ≃ₗ[V] P₂) :
    S.IsAlmostProjective P₁ ↔ S.IsAlmostProjective P₂ :=
  (S.isAlmostIso_of_bijective e.bijective).isAlmostProjective_iff

/-- Binary products of almost projective modules are almost projective. -/
theorem IsAlmostProjective.prod {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂]
    (h₁ : S.IsAlmostProjective P₁) (h₂ : S.IsAlmostProjective P₂) :
    S.IsAlmostProjective (P₁ × P₂) := by
  intro M N _ _ _ _ p hp f ε hε
  obtain ⟨g₁, hg₁⟩ := h₁.exists_comp_eq_smul p hp (f ∘ₗ LinearMap.inl V P₁ P₂) hε
  obtain ⟨g₂, hg₂⟩ := h₂.exists_comp_eq_smul p hp (f ∘ₗ LinearMap.inr V P₁ P₂) hε
  refine ⟨g₁.coprod g₂, LinearMap.ext fun x ↦ ?_⟩
  have h₁' : p (g₁ x.1) = ε • f (x.1, 0) := LinearMap.congr_fun hg₁ x.1
  have h₂' : p (g₂ x.2) = ε • f (0, x.2) := LinearMap.congr_fun hg₂ x.2
  rw [LinearMap.comp_apply, LinearMap.coprod_apply, map_add, h₁', h₂', ← smul_add, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, LinearMap.smul_apply]

/-- Arbitrary direct sums $\bigoplus_{i \in I} P_i$ of almost projective $V$-modules are almost
projective. -/
theorem IsAlmostProjective.directSum {S : BasicSetup V} {ι : Type w₁}
    {P : ι → Type v} [∀ i, AddCommGroup (P i)] [∀ i, _root_.Module V (P i)]
    (hP : ∀ i, S.IsAlmostProjective (P i)) :
    S.IsAlmostProjective (⨁ i, P i) := by
  classical
  intro M N _ _ _ _ p hp f ε hε
  have hlift (i : ι) : ∃ g : P i →ₗ[V] M, p ∘ₗ g = ε • (f ∘ₗ DirectSum.lof V ι P i) :=
    (hP i).exists_comp_eq_smul p hp (f ∘ₗ DirectSum.lof V ι P i) hε
  choose g hg using hlift
  refine ⟨DirectSum.toModule V ι M g, ?_⟩
  refine DirectSum.linearMap_ext V fun i ↦ ?_
  ext x
  simpa using LinearMap.congr_fun (hg i) x

/-- Direct sums $I \to_0 P$ of an almost projective $V$-module $P$ are almost projective. -/
theorem IsAlmostProjective.finsupp {S : BasicSetup V} (ι : Type w₁)
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P) :
    S.IsAlmostProjective (ι →₀ P) := by
  classical
  exact ((finsuppLEquivDirectSum V P ι).isAlmostProjective_iff (S := S)).mpr
    (IsAlmostProjective.directSum (P := fun _ : ι ↦ P) fun _ ↦ hP)

/-- Tensor products of almost projective $V$-modules are almost projective. -/
theorem IsAlmostProjective.tensorProduct {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂]
    (hP₁ : S.IsAlmostProjective P₁) (hP₂ : S.IsAlmostProjective P₂) :
    S.IsAlmostProjective (P₁ ⊗[V] P₂) := by
  intro M N _ _ _ _ p hp f ε hε
  let p_star : (P₂ →ₗ[V] M) →ₗ[V] (P₂ →ₗ[V] N) := LinearMap.llcomp V P₂ M N p
  have hcok : S.IsAlmostZero ((P₂ →ₗ[V] N) ⧸ LinearMap.range p_star) :=
    hP₂.isAlmostZero_quotient_llcomp p (isAlmostZero_quotient_range_of_surjective hp)
  obtain ⟨g', hg'⟩ := hP₁.exists_comp_eq_smul_of_isAlmostZero_quotient
    p_star hcok (TensorProduct.curry f) hε
  refine ⟨TensorProduct.uncurry (RingHom.id V) P₁ P₂ M g', ?_⟩
  apply TensorProduct.curry_injective
  ext x₁ x₂
  have hx := LinearMap.congr_fun (LinearMap.congr_fun hg' x₁) x₂
  simpa [p_star] using hx

/-- Scalar base change of an almost projective $V$-module along a commutative $V$-algebra $W$ is
almost projective over $(W, \mathfrak{m} W)$. -/
theorem IsAlmostProjective.baseChange {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P)
    (W : Type w₁) [CommRing W] [_root_.Algebra V W] :
    (S.baseChange W).IsAlmostProjective (W ⊗[V] P) := by
  intro M N _ _ _ _ p hp f δ hδ
  let _ : _root_.Module V M := _root_.Module.compHom M (algebraMap V W)
  have _ : IsScalarTower V W M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : _root_.Module V N := _root_.Module.compHom N (algebraMap V W)
  have _ : IsScalarTower V W N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [baseChange_ideal, Ideal.map] at hδ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hδ
  · rintro _ ⟨ε, hε, rfl⟩
    let pV : M →ₗ[V] N := p.restrictScalars V
    let fV : P →ₗ[V] N := f.restrictScalars V ∘ₗ TensorProduct.mk V W P 1
    obtain ⟨gV, hgV⟩ := hP.exists_comp_eq_smul pV hp fV hε
    refine ⟨gV.liftBaseChange W, ?_⟩
    apply LinearMap.restrictScalars_injective V
    apply TensorProduct.ext'
    intro w x
    have hx := LinearMap.congr_fun hgV x
    calc (p ∘ₗ gV.liftBaseChange W) (w ⊗ₜ[V] x)
        = w • p (gV x) := by simp
      _ = w • (ε • f (1 ⊗ₜ[V] x)) := by simpa [pV, fV] using congrArg (w • ·) hx
      _ = (algebraMap V W ε • f) (w ⊗ₜ[V] x) := by
        rw [LinearMap.smul_apply, algebraMap_smul, smul_comm w ε, ← map_smul, smul_tmul',
          smul_eq_mul, mul_one]
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    exact ⟨g₁ + g₂, by rw [LinearMap.comp_add, hg₁, hg₂, add_smul]⟩
  · rintro c x _ ⟨g, hg⟩
    exact ⟨c • g, by rw [LinearMap.comp_smul, hg, smul_eq_mul, mul_smul]⟩

/-- Every almost projective $V$-module $P$ is almost flat: for every injective $V$-linear map
$j : N_1 \hookrightarrow N_2$, the kernel $\ker(j \otimes_V \mathrm{id}_P)$ is almost zero. -/
theorem IsAlmostProjective.isAlmostZero_ker_rTensor {S : BasicSetup V} {P : Type v}
    [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P)
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommGroup N₁] [_root_.Module V N₁]
    [AddCommGroup N₂] [_root_.Module V N₂] (j : N₁ →ₗ[V] N₂) (hj : Function.Injective j) :
    S.IsAlmostZero (LinearMap.ker (j.rTensor P)) := by
  let F := P →₀ V
  let π : F →ₗ[V] P := Finsupp.linearCombination V id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective V P
  refine isAlmostZero_iff.mpr fun ε hε z ↦ ?_
  obtain ⟨sε, hsε⟩ := hP.exists_comp_eq_smul π hπ LinearMap.id hε
  have hinj : Function.Injective (j.rTensor F) :=
    _root_.Module.Flat.rTensor_preserves_injective_linearMap j hj
  have hcomm : j.rTensor F ∘ₗ sε.lTensor N₁ = sε.lTensor N₂ ∘ₗ j.rTensor P := by
    apply TensorProduct.ext'; intro _ _; rfl
  have hzF : j.rTensor F (sε.lTensor N₁ z.1) = 0 := by
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, LinearMap.mem_ker.mp z.2, map_zero]
  have hz0 : sε.lTensor N₁ z.1 = 0 := hinj (hzF.trans (map_zero _).symm)
  apply Subtype.ext
  calc (ε • z : LinearMap.ker (j.rTensor P)).1
      = (ε • LinearMap.id : P →ₗ[V] P).lTensor N₁ z.1 := by simp [LinearMap.lTensor_smul]
    _ = π.lTensor N₁ (sε.lTensor N₁ z.1) := by
        rw [← hsε, LinearMap.lTensor_comp, LinearMap.comp_apply]
    _ = 0 := by rw [hz0, map_zero]

/-- Every almost projective $V$-module over $S = (V, \mathfrak{m})$ is almost flat over $S$. -/
theorem IsAlmostProjective.isAlmostFlat {S : BasicSetup V} {P : Type v}
    [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P) :
    S.IsAlmostFlat P :=
  isAlmostFlat_iff.mpr fun _ _ _ _ _ _ j hj ↦ hP.isAlmostZero_ker_rTensor j hj

/-- If $P$ is almost projective over $S$, then its firmification
$\widetilde{\mathfrak{m}} \otimes_V P$
is a flat $V$-module. -/
theorem IsAlmostProjective.flat_tilde_tensor {S : BasicSetup V} {P : Type v}
    [AddCommGroup P] [_root_.Module V P] (hP : S.IsAlmostProjective P) :
    _root_.Module.Flat V (S.tilde ⊗[V] P) :=
  (isAlmostFlat_iff_flat_tilde_tensor S P).mp hP.isAlmostFlat

end General

end TauCeti.Almost.BasicSetup
