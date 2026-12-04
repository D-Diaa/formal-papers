module
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent.ConjugateSelfDual
import PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent.ChebotarevUniquenessRACSDC
public import PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent.TaylorPseudorepGlue
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RingTheory.Semisimple.Trace.Basic
/-! # Cyclic/Solvable Descent, Artin–Brauer Induction, and RACSDC Galois Closure
Proves cyclic and solvable tower Galois descent, twist classification and inert pinning, Artin's
induction theorem, finite-index induced continuous representations with Frobenius trace and
semisimplicity, Artin/Brauer base-change descent, and master RACSDC Galois closure theorems with
instantiated witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
public section
open scoped MonoidAlgebra Polynomial Matrix
namespace PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
open TauCeti
open PolynomialLaw (symmTrace TaylorRouquierPseudotrace)
open MonoidAlgebra (of single)
open QuotientGroup (mk' eq_one_iff leftRel_apply)
open Submodule (mem_bot mem_top mem_iSup_of_mem)
open Representation (asModule asModuleEquiv charTwist charTwist_apply charTwist_apply_apply
  IsSemisimpleRepresentation isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
  ofLinearCharacter)
open LinearMap (trace comp_apply smul_apply sum_apply)
open LinearEquiv (apply_symm_apply symm_apply_apply conj_apply)
open Finset (mem_filter mem_univ sum_congr sum_const card_univ univ sum_mul sum_comm sum_bij
  sum_filter sum_sub_distrib)
universe u v w w' w₃
/-! ### Internal Module and Representation Bridges -/
section Bridges
variable {K G V W : Type*}
private theorem rep_mul_inv_apply [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  change (ρ g * ρ g⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
private theorem asModule_smul_single [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (g : G) (c : K) (x : ρ.asModule) :
    ρ.asModuleEquiv (single g c • x) = c • ρ g (ρ.asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single]; rfl
private def piRep {ι : Type*} [CommRing K] [Group G] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] (ρ : ∀ i, Representation K G (M i)) : Representation K G (∀ i, M i) :=
  ⟨⟨fun g => LinearMap.pi fun i => (ρ i g).comp (LinearMap.proj i), by ext f i; simp⟩,
    fun _ _ => by ext f i; simp [map_mul]⟩
section FieldBridges
variable [Field K] [Group G] [AddCommGroup V] [Module K V]
private theorem isSimpleModule_asModule_of (ρ : Representation K G V) (hnt : Nontrivial V)
    (hsub : ∀ S : Submodule K V, (∀ g : G, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    IsSimpleModule K[G] ρ.asModule := by
  have : IsSimpleOrder (Submodule K[G] ρ.asModule) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isSimpleOrder_iff.mp
      { exists_pair_ne := let ⟨x, y, hxy⟩ := hnt.exists_pair_ne
          ⟨⊥, ⊤, fun h => by
            have hbt : (⊥ : Submodule K V) = ⊤ := congrArg Subrepresentation.toSubmodule h
            exact hxy <| ((mem_bot K).mp (hbt ▸ mem_top : x ∈ (⊥ : Submodule K V))).trans
              ((mem_bot K).mp (hbt ▸ mem_top : y ∈ (⊥ : Submodule K V))).symm⟩
        eq_bot_or_eq_top := fun W =>
          (hsub W.toSubmodule fun g _ hv => W.apply_mem_toSubmodule g hv).imp
            (fun h => Subrepresentation.toSubmodule_injective h)
            (fun h => Subrepresentation.toSubmodule_injective h) }
  exact ⟨⟩
private theorem isSchurSplit_asModule_iff (ρ : Representation K G V) :
    Module.IsSchurSplit K K[G] ρ.asModule ↔
      Nontrivial V ∧ (∀ S : Submodule K V, (∀ g : G, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (∀ u : Module.End K V, (∀ g : G, u ∘ₗ ρ g = ρ g ∘ₗ u) → ∃ c : K, ∀ v : V, u v = c • v) := by
  rw [Module.isSchurSplit_iff_forall_exists_smul]
  let eO := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let eE := Representation.IntertwiningMap.equivAlgEnd ρ
  refine ⟨fun ⟨hs, he⟩ => ⟨(Equiv.nontrivial_congr ρ.asModuleEquiv.toEquiv).mp hs.nontrivial,
      fun S hS => (hs.eq_bot_or_eq_top
          (⟨S, fun g _ hv => hS g _ hv⟩ : Subrepresentation ρ).asSubmodule).imp
        (fun hb => congrArg Subrepresentation.toSubmodule (eO.injective (hb.trans eO.map_bot.symm)))
        (fun ht => congrArg Subrepresentation.toSubmodule
          (eO.injective (ht.trans eO.map_top.symm))),
      fun u hu => let ⟨c, hc⟩ := he (eE ⟨u, hu⟩); ⟨c, fun v => hc v⟩⟩,
    fun ⟨hnt, hsub, hend⟩ => ⟨isSimpleModule_asModule_of ρ hnt hsub,
      fun f => let ⟨c, hc⟩ := hend (eE.symm f).toLinearMap (eE.symm f).isIntertwining'
        ⟨c, fun x => (congrArg (fun g : Module.End K[G] ρ.asModule => g x)
          (eE.apply_symm_apply f)).symm.trans (hc x)⟩⟩⟩
private theorem isSchurSplit_of_comp_subtype {H : Subgroup G} {ρ : Representation K G V}
    (h : Module.IsSchurSplit K K[H] (asModule (ρ.comp H.subtype))) :
    Module.IsSchurSplit K K[G] ρ.asModule :=
  let ⟨a, b, c⟩ := (isSchurSplit_asModule_iff (ρ.comp H.subtype)).mp h
  (isSchurSplit_asModule_iff ρ).mpr ⟨a, fun S hS => b S fun x => hS x.1, fun u hu => c u (hu ·.1)⟩
private theorem isSchurSplit_charTwist (χ : G →* Kˣ) {ρ : Representation K G V}
    (h : Module.IsSchurSplit K K[G] ρ.asModule) :
    Module.IsSchurSplit K K[G] (charTwist χ ρ).asModule :=
  let ⟨a, b, c⟩ := (isSchurSplit_asModule_iff ρ).mp h
  (isSchurSplit_asModule_iff (charTwist χ ρ)).mpr ⟨a, fun S hS => b S fun g v hv => by
      simpa [charTwist_apply_apply] using S.smul_mem ((χ g)⁻¹ : K) (hS g v hv),
    fun u hu => c u fun g => LinearMap.ext fun v => smul_right_injective V (Units.ne_zero (χ g))
      (by simpa [comp_apply, charTwist_apply_apply, map_smul] using LinearMap.congr_fun (hu g) v)⟩
private theorem isSchurSplit_comp_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {ρ : Representation K G₂ V} (h : Module.IsSchurSplit K K[G₂] ρ.asModule) :
    Module.IsSchurSplit K K[G₁] (asModule (ρ.comp e.toMonoidHom)) :=
  let ⟨a, b, c⟩ := (isSchurSplit_asModule_iff ρ).mp h
  (isSchurSplit_asModule_iff (ρ.comp e.toMonoidHom)).mpr
    ⟨a, fun S hS => b S fun g₂ v hv => by simpa using hS (e.symm g₂) v hv,
      fun u hu => c u fun g₂ => by simpa using hu (e.symm g₂)⟩
private theorem isSchurSplit_of_equiv [AddCommGroup W] [Module K W] {ρV : Representation K G V}
    {ρW : Representation K G W} (e : ρV.Equiv ρW)
    (h : Module.IsSchurSplit K K[G] ρW.asModule) : Module.IsSchurSplit K K[G] ρV.asModule :=
  (Module.isSchurSplit_congr_iff <| LinearEquiv.ofLinearMap
    (Representation.IntertwiningMap.equivLinearMapAsModule ρV ρW e.toIntertwiningMap)
    (Representation.IntertwiningMap.equivLinearMapAsModule ρW ρV e.symm.toIntertwiningMap)
    (LinearMap.ext fun _ => e.apply_symm_apply _)
    (LinearMap.ext fun _ => e.symm_apply_apply _)).mpr h
end FieldBridges
private theorem isSemisimpleModule_pi {R ι : Type*} [Ring R] [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (hss : ∀ i, IsSemisimpleModule R (M i)) :
    IsSemisimpleModule R (∀ i, M i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i => (LinearMap.single R M i).range) (fun i => have := hss i
      IsSemisimpleModule.of_surjective _ (LinearMap.surjective_rangeRestrict _))
    (eq_top_iff.mpr fun f _ => (show f = ∑ i, Pi.single i (f i) by ext j; simp) ▸
      Submodule.sum_mem _ fun i _ => mem_iSup_of_mem i ⟨f i, rfl⟩)
private def piAsModuleEquiv {ι : Type*} [Field K] [Group G] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] (ρ : ∀ i, Representation K G (M i)) :
    (piRep M ρ).asModule ≃ₗ[K[G]] (∀ i, (ρ i).asModule) :=
  ⟨⟨⟨fun f i => (ρ i).asModuleEquiv.symm ((piRep M ρ).asModuleEquiv f i),
      fun _ _ => by ext i; simp [map_add]⟩, fun r f => by
    ext i; apply (ρ i).asModuleEquiv.injective
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb =>
      simp only [RingHom.id_apply, Pi.smul_apply, add_smul, map_add, apply_symm_apply,
        Pi.add_apply] at ha hb ⊢; rw [ha, hb]
    | single g c =>
      simp only [RingHom.id_apply, Pi.smul_apply, apply_symm_apply]
      rw [asModule_smul_single, asModule_smul_single, apply_symm_apply]; simp [piRep]⟩,
    fun f => (piRep M ρ).asModuleEquiv.symm fun i => (ρ i).asModuleEquiv (f i),
    fun f => (piRep M ρ).asModuleEquiv.injective (by ext i; simp), fun _ => by ext i; simp⟩
end Bridges
/-! ### Section 1: Cyclic and Solvable Galois Descent -/
/-- A normal subgroup `H ◁ G` admits a cyclic coset decomposition of degree `m ≥ 1` with
generator `σ : G` when `σ ^ m ∈ H` and every `g : G` lies in a unique coset `σ ^ r * H`. -/
structure HasCyclicCosetDecomp {G : Type*} [Group G] (H : Subgroup G) (m : ℕ) (σ : G) : Prop where
  /-- `H` is normal in `G`. -/
  normal : H.Normal
  /-- The cyclic index `m` is positive. -/
  pos : 1 ≤ m
  /-- The `m`-th power of `σ` lies in `H`. -/
  pow_mem : σ ^ m ∈ H
  /-- Every `g : G` has a unique coset exponent `r : Fin m` with `(σ ^ r)⁻¹ * g ∈ H`. -/
  existsUnique_coset : ∀ g : G, ∃! r : Fin m, (σ ^ (r : ℕ))⁻¹ * g ∈ H
/-- Definitional characterization of `HasCyclicCosetDecomp`. -/
theorem hasCyclicCosetDecomp_iff {G : Type*} [Group G] (H : Subgroup G) (m : ℕ) (σ : G) :
    HasCyclicCosetDecomp H m σ ↔
      H.Normal ∧ 1 ≤ m ∧ σ ^ m ∈ H ∧ ∀ g : G, ∃! r : Fin m, (σ ^ (r : ℕ))⁻¹ * g ∈ H :=
  ⟨fun h => ⟨h.normal, h.pos, h.pow_mem, h.existsUnique_coset⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
section CosetHelpers
variable {G : Type*} [Group G] {H : Subgroup G} {m : ℕ} {σ : G} (hd : HasCyclicCosetDecomp H m σ)
private noncomputable def cosetRem (g : G) : Fin m := (hd.existsUnique_coset g).choose
private theorem cosetRem_spec (g : G) : (σ ^ (cosetRem hd g : ℕ))⁻¹ * g ∈ H :=
  (hd.existsUnique_coset g).choose_spec.1
private theorem cosetRem_unique {g : G} {r : Fin m} (hr : (σ ^ (r : ℕ))⁻¹ * g ∈ H) :
    cosetRem hd g = r := ((hd.existsUnique_coset g).choose_spec.2 r hr).symm
private noncomputable def cosetElem (g : G) : H := ⟨_, cosetRem_spec hd g⟩
private theorem pow_mul_cosetElem (g : G) : σ ^ (cosetRem hd g : ℕ) * (cosetElem hd g : G) = g :=
  mul_inv_cancel_left _ _
private theorem cosetRem_pow_mul (r : Fin m) {h : G} (hh : h ∈ H) :
    cosetRem hd (σ ^ (r : ℕ) * h) = r := cosetRem_unique hd (by simpa using hh)
private theorem cosetElem_pow_mul (r : Fin m) (h : H) : cosetElem hd (σ ^ (r : ℕ) * h) = h :=
  Subtype.ext <| by change (σ ^ (cosetRem hd _ : ℕ))⁻¹ * _ = _; rw [cosetRem_pow_mul hd r h.2]; simp
private theorem conj_pow_mem (hN : H.Normal) (σ : G) (k : ℕ) {h : G} (hh : h ∈ H) :
    (σ ^ k)⁻¹ * h * σ ^ k ∈ H := by simpa using hN.conj_mem' h hh (σ ^ k)
private theorem coset_mul_decomp (g₁ g₂ : G) :
    g₁ * g₂ = σ ^ ((cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ)) *
      ((⟨_, conj_pow_mem hd.normal σ (cosetRem hd g₂) (cosetElem hd g₁).2⟩ * cosetElem hd g₂
        : H) : G) := by
  conv_lhs => rw [← pow_mul_cosetElem hd g₁, ← pow_mul_cosetElem hd g₂]
  rw [pow_add]; simp [mul_assoc]
private theorem coset_mul_wrap (g₁ g₂ : G) (hle : m ≤ (cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ)) :
    g₁ * g₂ = σ ^ ((cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ) - m) *
      ((⟨σ ^ m, hd.pow_mem⟩ * (⟨_, conj_pow_mem hd.normal σ (cosetRem hd g₂) (cosetElem hd g₁).2⟩
        * cosetElem hd g₂) : H) : G) := by
  rw [coset_mul_decomp hd g₁ g₂, show (cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ) =
    ((cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ) - m) + m by omega, pow_add]; simp [mul_assoc]
private theorem comm_pow_of_conj_intertwine {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ρH : Representation K H V) (B : Module.End K V)
    (hB : ∀ h : H, B ∘ₗ ρH h = ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ B) :
    ∀ (k : ℕ) (h : H), ρH h * B ^ k =
      B ^ k * ρH ⟨(σ ^ k)⁻¹ * (h : G) * σ ^ k, conj_pow_mem hd.normal σ k h.2⟩
  | 0, _ => by simp
  | k + 1, h => by
    have h1 (h' : H) : ρH h' * B = B *
        ρH ⟨σ⁻¹ * h' * σ, by simpa using hd.normal.conj_mem' _ h'.2 σ⟩ := by
      let h'' : H := ⟨σ⁻¹ * h' * σ, by simpa using hd.normal.conj_mem' _ h'.2 σ⟩
      simpa [Module.End.mul_eq_comp, show (⟨σ * h'' * σ⁻¹, hd.normal.conj_mem _ h''.2 σ⟩ : H) = h'
        by ext; simp [h'', mul_assoc]] using (hB h'').symm
    rw [pow_succ, ← mul_assoc, comm_pow_of_conj_intertwine ρH B hB k h, mul_assoc, h1,
      show (⟨σ⁻¹ * ((σ ^ k)⁻¹ * h * σ ^ k) * σ, _⟩ : H) =
        ⟨(σ ^ (k + 1))⁻¹ * h * σ ^ (k + 1), conj_pow_mem hd.normal σ (k + 1) h.2⟩ by
          ext; simp [pow_succ, mul_assoc], ← mul_assoc]
end CosetHelpers
section CyclicMain
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
/-- **Cyclic Galois Descent.** -/
theorem exists_cyclicDescentRep [IsAlgClosed K]
    {H : Subgroup G} {m : ℕ} {σ : G} (hd : HasCyclicCosetDecomp H m σ) (ρH : Representation K H V)
    (hsplit : Module.IsSchurSplit K K[H] ρH.asModule) (A : V ≃ₗ[K] V)
    (hA : ∀ h : H, A.toLinearMap ∘ₗ ρH h =
      ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ A.toLinearMap) :
    ∃ (ρ : Representation K G V) (α : Kˣ),
      ρ.comp H.subtype = ρH ∧ ρ σ = (α⁻¹ : K) • A.toLinearMap ∧
      Module.IsSchurSplit K K[G] ρ.asModule ∧ IsSimpleModule K[G] ρ.asModule := by
  have : Nontrivial V := ((isSchurSplit_asModule_iff ρH).mp hsplit).1
  let σmH : H := ⟨σ ^ m, hd.pow_mem⟩; let u : Module.End K V := A.toLinearMap ^ m * ρH σmH⁻¹
  obtain ⟨c, hc⟩ := ((isSchurSplit_asModule_iff ρH).mp hsplit).2.2 u fun h => by
    change u * ρH h = ρH h * u
    rw [show u * ρH h = A.toLinearMap ^ m * ρH (σmH⁻¹ * h) by simp [u, map_mul, mul_assoc],
      show σmH⁻¹ * h = ⟨_, conj_pow_mem hd.normal σ m h.2⟩ * σmH⁻¹ by ext; simp [σmH], map_mul,
      ← mul_assoc, ← comm_pow_of_conj_intertwine hd ρH A.toLinearMap hA m h, mul_assoc]
  have hc_ne : c ≠ 0 := fun hc0 => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hApow : ∀ k, A.toLinearMap ^ k = ((A ^ k : V ≃ₗ[K] V) : V →ₗ[K] V) := fun k => by
      induction k with | zero => rfl | succ k ih => rw [pow_succ, pow_succ, ih]; rfl
    have h2 : ρH σmH⁻¹ v = 0 := (A ^ m).injective <| by
      change ((A ^ m : V ≃ₗ[K] V) : V →ₗ[K] V) (ρH σmH⁻¹ v) = (A ^ m) 0
      rw [← hApow m, map_zero]; simpa only [u, mul_apply_eq_comp, hc0, zero_smul] using hc v
    exact hv (by rw [← rep_mul_inv_apply ρH σmH v, h2, map_zero])
  have hm0 : 0 < m := hd.pos; obtain ⟨α0, hα0⟩ := IsAlgClosed.exists_pow_nat_eq c hm0
  let α : Kˣ := Units.mk0 α0 fun h0 => hc_ne (by rw [← hα0, h0, zero_pow hm0.ne'])
  let B : Module.End K V := (α⁻¹ : K) • A.toLinearMap
  have hB_comm (h : H) : B ∘ₗ ρH h = ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ B := by
    simp [B, LinearMap.smul_comp, LinearMap.comp_smul, hA h]
  have hB_pow : B ^ m = ρH σmH := by
    rw [show B ^ m = ((α⁻¹ : K) ^ m) • (A.toLinearMap ^ m) by simp [B, smul_pow],
      show A.toLinearMap ^ m = c • ρH σmH from LinearMap.ext fun v => by
        simpa [u, rep_mul_inv_apply ρH σmH⁻¹ v] using hc (ρH σmH v), smul_smul,
      show (α⁻¹ : K) ^ m * c = 1 by
        rw [← hα0, inv_pow, show α0 = (α : K) from rfl,
          inv_mul_cancel₀ (pow_ne_zero m (Units.ne_zero α))], one_smul]
  let ρFun (g : G) : Module.End K V := B ^ (cosetRem hd g : ℕ) * ρH (cosetElem hd g)
  have hρ_pm (r : Fin m) (h : H) : ρFun (σ ^ (r : ℕ) * (h : G)) = B ^ (r : ℕ) * ρH h := by
    simp [ρFun, cosetRem_pow_mul hd r h.2, cosetElem_pow_mul hd r h]
  let ρ : Representation K G V := ⟨⟨ρFun, by simpa using hρ_pm ⟨0, hd.pos⟩ 1⟩, fun g₁ g₂ => by
      dsimp only
      set r₁ := cosetRem hd g₁; set h₁ := cosetElem hd g₁
      set r₂ := cosetRem hd g₂; set h₂ := cosetElem hd g₂
      let h₁' : H := ⟨_, conj_pow_mem hd.normal σ r₂ h₁.2⟩
      have hcomp : ρFun g₁ * ρFun g₂ = B ^ ((r₁ : ℕ) + (r₂ : ℕ)) * ρH (h₁' * h₂) := by
        change (B ^ (r₁ : ℕ) * ρH h₁) * (B ^ (r₂ : ℕ) * ρH h₂) = _
        rw [mul_assoc, ← mul_assoc (ρH h₁), comm_pow_of_conj_intertwine hd ρH B hB_comm r₂ h₁,
          ← mul_assoc (B ^ (r₁ : ℕ)), ← mul_assoc (B ^ (r₁ : ℕ)), ← pow_add, mul_assoc, ← map_mul]
      by_cases hlt : (r₁ : ℕ) + (r₂ : ℕ) < m
      · rw [coset_mul_decomp hd g₁ g₂, hρ_pm ⟨_, hlt⟩ (h₁' * h₂), hcomp]
      · rw [coset_mul_wrap hd g₁ g₂ (by omega), hρ_pm ⟨_, by omega⟩ (σmH * (h₁' * h₂)), hcomp]
        conv_rhs => rw [show (r₁ : ℕ) + (r₂ : ℕ) = ((r₁ : ℕ) + (r₂ : ℕ) - m) + m by omega]
        rw [pow_add, mul_assoc, hB_pow, ← map_mul]⟩
  have hcompH : ρ.comp H.subtype = ρH := by
    ext h v; simpa [ρ] using congrArg (fun f : Module.End K V => f v) (hρ_pm ⟨0, hd.pos⟩ h)
  have hsplitG := isSchurSplit_of_comp_subtype (H := H) (ρ := ρ) (by rw [hcompH]; exact hsplit)
  refine ⟨ρ, α, hcompH, ?_, hsplitG, hsplitG.isSimpleModule⟩; by_cases hm1 : m = 1
  · have hσH : σ ∈ H := by simpa [hm1] using hd.pow_mem
    simpa [ρ, B, show B = ρH ⟨σ, hσH⟩ by simpa [hm1, σmH] using hB_pow] using
      hρ_pm ⟨0, hd.pos⟩ ⟨σ, hσH⟩
  · simpa [ρ, B] using hρ_pm ⟨1, by omega⟩ 1
/-- **Continuous Cyclic Galois Descent.** -/
theorem exists_cyclicDescentContinuousRep [IsAlgClosed K] [TopologicalSpace K]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V]
    [IsModuleTopology K V] {H : Subgroup G} {m : ℕ} {σ : G} (hd : HasCyclicCosetDecomp H m σ)
    (hHopen : IsOpen (H : Set G)) (ρH : ContinuousRep H K V)
    (hsplit : Module.IsSchurSplit K K[H] ρH.toRepresentation.asModule) (A : V ≃ₗ[K] V)
    (hA : ∀ h : H, A.toLinearMap ∘ₗ ρH.toRepresentation h =
      ρH.toRepresentation ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ A.toLinearMap) :
    ∃ (ρ : ContinuousRep G K V) (α : Kˣ),
      ρ.toRepresentation.comp H.subtype = ρH.toRepresentation ∧ ρ σ = (α⁻¹ : K) • A.toLinearMap ∧
      Module.IsSchurSplit K K[G] ρ.toRepresentation.asModule := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd K V
  have : ContinuousSMul K V := IsModuleTopology.toContinuousSMul K V
  obtain ⟨ρ, α, hcompH, hρσ, hsplitG, _⟩ :=
    exists_cyclicDescentRep hd ρH.toRepresentation hsplit A hA
  refine ⟨⟨ρ, continuous_iff_continuousAt.mpr fun ⟨g₀, _⟩ => ?_⟩, α, hcompH, hρσ, hsplitG⟩
  set r₀ := cosetRem hd g₀; let W : Set G := (fun g => (σ ^ (r₀ : ℕ))⁻¹ * g) ⁻¹' (H : Set G)
  exact (show ContinuousOn (fun p : G × V => ρ p.1 p.2) (W ×ˢ Set.univ) by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (IsModuleTopology.continuous_of_linearMap (ρ (σ ^ (r₀ : ℕ)))).comp
      (ρH.continuous_action.comp ((Continuous.subtype_mk
        (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
        fun x : ↥(W ×ˢ (Set.univ : Set V)) => x.2.1).prodMk
        (continuous_snd.comp continuous_subtype_val))) using 1
    ext ⟨⟨g, v⟩, ⟨hg, _⟩⟩; simp only [Set.domRestrict_apply, Function.comp_apply]
    rw [show ρ g = ρ (σ ^ (r₀ : ℕ)) * ρ ((⟨(σ ^ (r₀ : ℕ))⁻¹ * g, hg⟩ : H) : G) by
      rw [← map_mul, mul_inv_cancel_left], mul_apply_eq_comp]
    exact congrArg (ρ (σ ^ (r₀ : ℕ))) (congrArg (fun f : Module.End K V => f v)
      (DFunLike.congr_fun hcompH ⟨(σ ^ (r₀ : ℕ))⁻¹ * g, hg⟩))).continuousAt
    (((hHopen.preimage (continuous_const.mul continuous_id)).prod isOpen_univ).mem_nhds
      ⟨cosetRem_spec hd g₀, trivial⟩)
/-- Distinct characters trivial on `H` produce non-isomorphic twists when `ρ|_H` is Schur-split. -/
theorem isEmpty_equiv_charTwist_of_ne_on_quotient {H : Subgroup G} (ρ : Representation K G V)
    (hsplit : Module.IsSchurSplit K K[H] (asModule (ρ.comp H.subtype)))
    {χ₁ χ₂ : G →* Kˣ} (hχ₁ : ∀ h : H, χ₁ h = 1) (hχ₂ : ∀ h : H, χ₂ h = 1) (hne : χ₁ ≠ χ₂) :
    IsEmpty ((charTwist χ₁ ρ).Equiv (charTwist χ₂ ρ)) := by
  refine ⟨fun e => hne (MonoidHom.ext fun g => Units.ext ?_)⟩
  have : Nontrivial V := ((isSchurSplit_asModule_iff (ρ.comp H.subtype)).mp hsplit).1
  obtain ⟨c, hc⟩ := ((isSchurSplit_asModule_iff (ρ.comp H.subtype)).mp hsplit).2.2 e.toLinearMap
    fun h => by simpa [charTwist_apply, hχ₁ h, hχ₂ h] using e.isIntertwining' (h : G)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V); have he : ∀ v : V, e v = c • v := hc
  have hc_ne : c ≠ 0 := fun hc0 => hv₀ (e.toLinearEquiv.injective
    ((show e v₀ = 0 by simpa [hc0] using he v₀).trans (map_zero e.toLinearEquiv).symm))
  have hg : e ((χ₁ g : K) • ρ g (ρ g⁻¹ v₀)) = (χ₂ g : K) • ρ g (e (ρ g⁻¹ v₀)) := by
    simpa [charTwist_apply] using LinearMap.congr_fun (e.isIntertwining' g) (ρ g⁻¹ v₀)
  rw [rep_mul_inv_apply, he, he, smul_smul, map_smul, rep_mul_inv_apply, smul_smul] at hg
  exact mul_right_cancel₀ hc_ne ((mul_comm (χ₁ g : K) c).trans (smul_left_injective K hv₀ hg))
/-- **Classification of all `m` Cyclic Extensions.** -/
theorem cyclicDescent_extensions_equiv_chars {H : Subgroup G} {m : ℕ} {σ : G}
    (hd : HasCyclicCosetDecomp H m σ) {ρH : Representation K H V}
    (hsplit : Module.IsSchurSplit K K[H] ρH.asModule) (ρ₁ ρ₂ : Representation K G V)
    (h₁ : ρ₁.comp H.subtype = ρH) (h₂ : ρ₂.comp H.subtype = ρH) :
    ∃! χ : G →* Kˣ, (∀ h : H, χ h = 1) ∧ Nonempty (ρ₂.Equiv (charTwist χ ρ₁)) := by
  have : Nontrivial V := ((isSchurSplit_asModule_iff ρH).mp hsplit).1
  let u : Module.End K V := ρ₂ σ * ρ₁ σ⁻¹
  obtain ⟨c, hc⟩ := ((isSchurSplit_asModule_iff ρH).mp hsplit).2.2 u fun h => by
    change u * ρH h = ρH h * u
    let h' : H := ⟨σ⁻¹ * (h : G) * σ, by simpa using hd.normal.conj_mem' _ h.2 σ⟩
    rw [mul_assoc, show ρ₁ σ⁻¹ * ρH h = ρH h' * ρ₁ σ⁻¹ by
        rw [← h₁]; change ρ₁ σ⁻¹ * ρ₁ h = ρ₁ h' * ρ₁ σ⁻¹
        rw [← map_mul, ← map_mul]; congr 1; simp [h', mul_assoc],
      ← mul_assoc, show ρ₂ σ * ρH h' = ρH h * ρ₂ σ by
        rw [← h₂]; change ρ₂ σ * ρ₂ h' = ρ₂ h * ρ₂ σ
        rw [← map_mul, ← map_mul]; congr 1; simp [h', mul_assoc], mul_assoc]
  have hρ₂σ : ρ₂ σ = c • ρ₁ σ := LinearMap.ext fun v => by
    simpa [u, rep_mul_inv_apply ρ₁ σ⁻¹ v] using hc (ρ₁ σ v)
  have hcm : c ^ m = 1 := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hsame : ρ₂ (σ ^ m) = ρ₁ (σ ^ m) := (DFunLike.congr_fun h₂ ⟨σ ^ m, hd.pow_mem⟩).trans
      (DFunLike.congr_fun h₁ ⟨σ ^ m, hd.pow_mem⟩).symm
    have hpow : ρ₁ (σ ^ m) = c ^ m • ρ₁ (σ ^ m) := by
      conv_lhs => rw [← hsame]; rw [map_pow, hρ₂σ, smul_pow, ← map_pow]
    have hact := LinearMap.congr_fun hpow (ρ₁ (σ ^ m)⁻¹ v₀)
    simp only [LinearMap.smul_apply, rep_mul_inv_apply] at hact
    exact smul_left_injective K hv₀ (by simpa using hact.symm)
  let lam : Kˣ := Units.mk0 c fun hc0 => zero_ne_one (by
    rw [hc0, zero_pow (by have := hd.pos; omega)] at hcm; exact hcm)
  have hlam_pow : lam ^ m = 1 := Units.ext (by simpa [lam] using hcm)
  let χ : G →* Kˣ := ⟨⟨fun g => lam ^ (cosetRem hd g : ℕ),
      by rw [cosetRem_unique hd (r := ⟨0, hd.pos⟩) (by simp)]; simp⟩, fun g₁ g₂ => by
    dsimp only; by_cases hlt : (cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ) < m
    · rw [coset_mul_decomp hd g₁ g₂, cosetRem_pow_mul hd ⟨_, hlt⟩ (Subtype.prop _), pow_add]
    · rw [coset_mul_wrap hd g₁ g₂ (by omega), cosetRem_pow_mul hd ⟨_, by omega⟩ (Subtype.prop _),
        ← mul_one (lam ^ _), ← hlam_pow, ← pow_add,
        show ((cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ) - m) + m =
          (cosetRem hd g₁ : ℕ) + (cosetRem hd g₂ : ℕ) by omega, pow_add]⟩
  have hχH (h : H) : χ h = 1 := by
    change lam ^ (cosetRem hd (h : G) : ℕ) = 1
    rw [cosetRem_unique hd (r := ⟨0, hd.pos⟩) (by simp [h.2])]; simp
  have hρ₂_eq : ρ₂ = charTwist χ ρ₁ := by
    ext g v; rw [charTwist_apply_apply]; set r := cosetRem hd g; set h := cosetElem hd g
    have hH : ρ₂ (h : G) = ρ₁ (h : G) :=
      (DFunLike.congr_fun h₂ h).trans (DFunLike.congr_fun h₁ h).symm
    rw [show (χ g : K) = c ^ (r : ℕ) by change ((lam ^ (r : ℕ) : Kˣ) : K) = _; simp [lam],
      show ρ₂ g = c ^ (r : ℕ) • ρ₁ g by
        rw [← pow_mul_cosetElem hd g, map_mul, map_mul, map_pow, map_pow, hρ₂σ, smul_pow, hH,
          smul_mul_assoc], LinearMap.smul_apply]
  refine ⟨χ, ⟨hχH, ⟨hρ₂_eq ▸ Representation.Equiv.refl ρ₂⟩⟩, fun χ' ⟨hχ'H, ⟨e'⟩⟩ =>
    by_contra fun hne =>
      (isEmpty_equiv_charTwist_of_ne_on_quotient ρ₁ (by rw [h₁]; exact hsplit) hχ'H hχH hne).false
        (e'.symm.trans (hρ₂_eq ▸ Representation.Equiv.refl ρ₂))⟩
private theorem continuous_char_of_open_ker [TopologicalSpace K] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hHopen : IsOpen (H : Set G)) (χ : G →* Kˣ)
    (hχ : ∀ h : H, χ h = 1) : Continuous fun g : G => (χ g : K) :=
  continuous_iff_continuousAt.mpr fun g₀ =>
    ((continuousOn_const (c := (χ g₀ : K))).congr fun g hg => by
      have h1 : χ (g₀⁻¹ * g) = 1 := hχ ⟨g₀⁻¹ * g, hg⟩
      rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact congrArg Units.val h1.symm).continuousAt
      ((hHopen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp))
private def continuousCharTwist [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace V]
    [ContinuousSMul K V] (χ : G →* Kˣ) (hχ : Continuous fun g : G => (χ g : K))
    (ρ : ContinuousRep G K V) : ContinuousRep G K V :=
  ⟨charTwist χ ρ.toRepresentation, by
    convert (hχ.comp continuous_fst).smul ρ.continuous_action using 1
    ext ⟨g, v⟩; exact charTwist_apply_apply χ ρ.toRepresentation g v⟩
/-- **Unique Twist Pinning by Dense Trace.** -/
theorem cyclicDescent_unique_twist_of_dense_trace [CharZero K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] [TopologicalSpace G] [IsTopologicalGroup G]
    [FiniteDimensional K V] [TopologicalSpace V] [IsModuleTopology K V] {H : Subgroup G}
    (hHopen : IsOpen (H : Set G)) (ρ : ContinuousRep G K V)
    (hsplit : Module.IsSchurSplit K K[H] (asModule (ρ.toRepresentation.comp H.subtype)))
    {S : Set G} (hS : Dense S) (t : G → K) {χ₁ χ₂ : G →* Kˣ}
    (hχ₁ : ∀ h : H, χ₁ h = 1) (hχ₂ : ∀ h : H, χ₂ h = 1)
    (ht₁ : ∀ g ∈ S, trace K V (charTwist χ₁ ρ.toRepresentation g) = t g)
    (ht₂ : ∀ g ∈ S, trace K V (charTwist χ₂ ρ.toRepresentation g) = t g) : χ₁ = χ₂ := by
  by_contra hne; have : ContinuousSMul K V := IsModuleTopology.toContinuousSMul K V
  have hss (χ : G →* Kˣ) : (charTwist χ ρ.toRepresentation).IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr <|
      have := (isSchurSplit_charTwist χ (isSchurSplit_of_comp_subtype hsplit)).isSimpleModule
      inferInstance
  obtain ⟨e⟩ := chebotarev_uniqueness_of_dense_trace
    (ρ₁ := continuousCharTwist χ₁ (continuous_char_of_open_ker hHopen χ₁ hχ₁) ρ)
    (ρ₂ := continuousCharTwist χ₂ (continuous_char_of_open_ker hHopen χ₂ hχ₂) ρ)
    (hss χ₁) (hss χ₂) hS fun g hg => (ht₁ g hg).trans (ht₂ g hg).symm
  exact (isEmpty_equiv_charTwist_of_ne_on_quotient ρ.toRepresentation hsplit hχ₁ hχ₂ hne).false e
/-- **Unique Twist Pinning by Inert Frobenius Trace.** -/
theorem cyclicDescent_pin_twist_of_inert_trace {H : Subgroup G} {m : ℕ} {σ : G}
    (hd : HasCyclicCosetDecomp H m σ) (ρ : Representation K G V) {g₀ : G} {h₀ : H}
    (hg₀ : g₀ = σ * (h₀ : G)) (htr_ne : trace K V (ρ g₀) ≠ 0) (t : G → K) {χ : G →* Kˣ}
    (hχH : ∀ h : H, χ h = 1) (ht : trace K V (charTwist χ ρ g₀) = t g₀) :
    (χ σ : K) = t g₀ / trace K V (ρ g₀) ∧
    ∀ χ' : G →* Kˣ, (∀ h : H, χ' h = 1) → trace K V (charTwist χ' ρ g₀) = t g₀ → χ' = χ := by
  have hpin (ψ : G →* Kˣ) (hψH : ∀ h : H, ψ h = 1) (hψt : trace K V (charTwist ψ ρ g₀) = t g₀) :
      (ψ σ : K) = t g₀ / trace K V (ρ g₀) := by
    rw [charTwist_apply, LinearMap.map_smul, smul_eq_mul,
      show ψ g₀ = ψ σ by rw [hg₀, map_mul, hψH h₀, mul_one]] at hψt
    exact eq_div_of_mul_eq htr_ne hψt
  refine ⟨hpin χ hχH ht, fun χ' hχ'H hχ't => MonoidHom.ext fun g => ?_⟩
  have hσ : χ' σ = χ σ := Units.ext ((hpin χ' hχ'H hχ't).trans (hpin χ hχH ht).symm)
  rw [← pow_mul_cosetElem hd g, map_mul, map_mul, map_pow, map_pow, hσ, hχ'H, hχH]
/-- **Solvable Tower Galois Descent.** -/
theorem exists_solvableTowerDescentRep [IsAlgClosed K]
    {H : Subgroup G} {s : ℕ} (Gchain : Fin (s + 1) → Subgroup G) (h0 : Gchain 0 = H)
    (htop : Gchain (Fin.last s) = ⊤) (hle : ∀ i : Fin s, Gchain i.castSucc ≤ Gchain i.succ)
    (m : Fin s → ℕ) (σ : ∀ i : Fin s, Gchain i.succ)
    (hcyc : ∀ i : Fin s,
      HasCyclicCosetDecomp ((Gchain i.castSucc).subgroupOf (Gchain i.succ)) (m i) (σ i))
    (ρH : Representation K H V) (hsplit : Module.IsSchurSplit K K[H] ρH.asModule)
    (hstep : ∀ (i : Fin s) (ρi : Representation K (Gchain i.castSucc) V),
      (∀ (h : H) (hh : h.1 ∈ Gchain i.castSucc), ρi ⟨h.1, hh⟩ = ρH h) →
      ∃ (χ : Gchain i.castSucc →* Kˣ) (A : V ≃ₗ[K] V),
        (∀ (h : H) (hh : h.1 ∈ Gchain i.castSucc), χ ⟨h.1, hh⟩ = 1) ∧
        ∀ x : (Gchain i.castSucc).subgroupOf (Gchain i.succ),
          let x' : Gchain i.castSucc := ⟨x.1.1, x.2⟩; let conjx : Gchain i.castSucc :=
            ⟨((σ i) * x.1 * (σ i)⁻¹).1, (hcyc i).normal.conj_mem _ x.2 (σ i)⟩
          A.toLinearMap ∘ₗ charTwist χ ρi x' = charTwist χ ρi conjx ∘ₗ A.toLinearMap) :
    ∃ ρ : Representation K G V, ρ.comp H.subtype = ρH ∧ Module.IsSchurSplit K K[G] ρ.asModule := by
  have hHle (k : Fin (s + 1)) : H ≤ Gchain k := by
    induction k using Fin.induction with
    | zero => exact h0.symm.le | succ j ih => exact ih.trans (hle j)
  have hclaim (k : Fin (s + 1)) : ∃ ρk : Representation K (Gchain k) V,
      (∀ (h : H) (hh : h.1 ∈ Gchain k), ρk ⟨h.1, hh⟩ = ρH h) ∧
      Module.IsSchurSplit K K[Gchain k] ρk.asModule := by
    induction k using Fin.induction with
    | zero =>
      let e0 := MulEquiv.subgroupCongr h0
      exact ⟨ρH.comp e0.toMonoidHom, fun _ _ => congrArg ρH (Subtype.ext rfl),
        isSchurSplit_comp_mulEquiv e0 hsplit⟩
    | succ j ih =>
      obtain ⟨ρj, hρjH, hsplitj⟩ := ih; obtain ⟨χ, A, hχH, hA⟩ := hstep j ρj hρjH
      let eSub := Subgroup.subgroupOfEquivOfLe (hle j)
      obtain ⟨ρnext, _, hcomp, _, hsplitNext, _⟩ := exists_cyclicDescentRep (hcyc j)
        ((charTwist χ ρj).comp eSub.toMonoidHom)
        (isSchurSplit_comp_mulEquiv eSub (isSchurSplit_charTwist χ hsplitj)) A hA
      exact ⟨ρnext, fun h hh => by
        have hh0 := hHle j.castSucc h.2
        simpa [charTwist_apply, show eSub ⟨⟨h.1, hh⟩, hh0⟩ = ⟨h.1, hh0⟩ from Subtype.ext rfl,
          hχH h hh0, hρjH h hh0] using DFunLike.congr_fun hcomp ⟨⟨h.1, hh⟩, hh0⟩, hsplitNext⟩
  obtain ⟨ρtop, hρtopH, hsplitTop⟩ := hclaim (Fin.last s)
  let eTop := Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)
  exact ⟨ρtop.comp eTop.toMonoidHom, by
    ext h v; have hh := hHle (Fin.last s) h.2
    simp [show eTop h.1 = ⟨h.1, hh⟩ from Subtype.ext rfl, hρtopH h hh],
    isSchurSplit_comp_mulEquiv eTop hsplitTop⟩
end CyclicMain
/-! ### Shared Non-Abelian `O(3, ℚ)` Schur-Split Representation & Cyclic Descent Witnesses -/
private def diagFlip : Matrix.orthogonalGroup (Fin 3) ℚ := ⟨Matrix.diagonal ![-1, 1, 1], by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]⟩
private def cycPerm : Matrix.orthogonalGroup (Fin 3) ℚ :=
  ⟨Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]⟩
private def orthFinThreeRep (K : Type*) [Field K] [CharZero K] :
    Representation K (Matrix.orthogonalGroup (Fin 3) ℚ) (Fin 3 → K) :=
  ⟨⟨fun g => Matrix.toLin' (g.1.map (Rat.castHom K)), by
    rw [Submonoid.coe_one, Matrix.map_one (Rat.castHom K) (map_zero _) (map_one _),
      Matrix.toLin'_one]; rfl⟩,
   fun _ _ => by dsimp only; rw [Submonoid.coe_mul, Matrix.map_mul, Matrix.toLin'_mul]; rfl⟩
private theorem orthFinThreeRep_isSchurSplit (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    Module.IsSchurSplit K K[Matrix.orthogonalGroup (Fin 3) ℚ] (orthFinThreeRep K).asModule := by
  let ρ := orthFinThreeRep K; let e (k : Fin 3) : Fin 3 → K := Pi.single k 1
  have hflip (v : Fin 3 → K) : ρ diagFlip v = ![-v 0, v 1, v 2] := funext fun i => by
    fin_cases i <;> simp [ρ, orthFinThreeRep, diagFlip, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hcyc (v : Fin 3 → K) : ρ cycPerm v = ![v 2, v 0, v 1] := funext fun i => by
    fin_cases i <;> simp [ρ, orthFinThreeRep, cycPerm, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
  have : FiniteDimensional K ρ.asModule := ρ.asModuleEquiv.symm.finiteDimensional
  have : IsSimpleModule K[Matrix.orthogonalGroup (Fin 3) ℚ] ρ.asModule :=
    isSimpleModule_asModule_of ρ inferInstance fun S hS => by
      by_cases hbot : S = ⊥; · exact Or.inl hbot
      refine Or.inr (eq_top_iff.mpr fun w _ => ?_)
      obtain ⟨v, hvS, hvne⟩ : ∃ v ∈ S, v ≠ 0 := by
        by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun v hv => (mem_bot K).mpr (h v hv))
      obtain ⟨v', hv'S, hv'0⟩ : ∃ v' ∈ S, v' 0 ≠ 0 := by
        by_cases h0 : v 0 ≠ 0; · exact ⟨v, hvS, h0⟩
        by_cases h2 : v 2 ≠ 0; · exact ⟨ρ cycPerm v, hS cycPerm v hvS, by rw [hcyc]; exact h2⟩
        by_cases h1 : v 1 ≠ 0
        · exact ⟨ρ cycPerm (ρ cycPerm v), hS cycPerm _ (hS cycPerm v hvS), by simp [hcyc, h1]⟩
        · exact absurd (funext fun i => by fin_cases i <;> tauto) hvne
      have he0 : e 0 ∈ S := by
        have h := S.smul_mem ((2 : K) * v' 0)⁻¹ (show (2 * v' 0) • e 0 ∈ S from
          (funext fun i => by rw [Pi.sub_apply, hflip]; fin_cases i <;>
            simp [e, sub_neg_eq_add, two_mul] : v' - ρ diagFlip v' = (2 * v' 0) • e 0) ▸
              S.sub_mem hv'S (hS diagFlip v' hv'S))
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hv'0), one_smul] at h
      have hce0 : ρ cycPerm (e 0) = e 1 := by rw [hcyc]; ext i; fin_cases i <;> simp [e]
      have hce1 : ρ cycPerm (e 1) = e 2 := by rw [hcyc]; ext i; fin_cases i <;> simp [e]
      rw [show w = w 0 • e 0 + w 1 • e 1 + w 2 • e 2 from funext fun i => by
        fin_cases i <;> simp [e]]
      exact S.add_mem (S.add_mem (S.smul_mem _ he0) (S.smul_mem _ (hce0 ▸ hS cycPerm _ he0)))
        (S.smul_mem _ (hce1 ▸ hS cycPerm _ (hce0 ▸ hS cycPerm _ he0)))
  exact Module.IsSchurSplit.of_isAlgClosed
private theorem cyclicDescent_orth_int_witness (m : ℕ) (hm : 1 ≤ m) [NeZero m]
    (ω : (AlgebraicClosure ℚ)ˣ) (hωm : ω ^ m = 1) (hωne : ω ≠ 1) :
    let K := AlgebraicClosure ℚ; let G := Matrix.orthogonalGroup (Fin 3) ℚ × Multiplicative (ZMod m)
    ∃ (H : Subgroup G) (σ : G) (ρH : Representation K H (Fin 3 → K))
      (ρ : Representation K G (Fin 3 → K)) (A : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (α : Kˣ)
      (ω' : Kˣ) (χ : G →* Kˣ) (g₀ : G) (h₀ : H) (hd : HasCyclicCosetDecomp H m σ),
      ρ.comp H.subtype = ρH ∧ Module.IsSchurSplit K K[H] ρH.asModule ∧
      Module.IsSchurSplit K K[G] ρ.asModule ∧
      (∀ h : H, A.toLinearMap ∘ₗ ρH h =
        ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ A.toLinearMap) ∧
      ρ σ = (α⁻¹ : K) • A.toLinearMap ∧ (α ^ m ≠ 1) ∧ (ω' ^ m = 1 ∧ ω' ≠ 1) ∧
      (∀ h : H, χ h = 1) ∧ χ σ = ω' ∧ IsEmpty (ρ.Equiv (charTwist χ ρ)) ∧
      g₀ = σ * (h₀ : G) ∧ trace K (Fin 3 → K) (ρ g₀) ≠ 0 ∧
      (∀ χ' : G →* Kˣ, (∀ h : H, χ' h = 1) →
        trace K (Fin 3 → K) (charTwist χ' ρ g₀) = trace K (Fin 3 → K) (charTwist χ ρ g₀) →
          χ' = χ) := by
  intro K G; let H : Subgroup G := (MonoidHom.snd _ _).ker
  let σ : G := (1, Multiplicative.ofAdd (1 : ZMod m))
  have hσ2 (k : ℕ) : (σ ^ k).2.toAdd = (k : ZMod m) := by change k • (1 : ZMod m) = _; simp
  have hd : HasCyclicCosetDecomp H m σ := ⟨MonoidHom.normal_ker _, hm,
    by change (σ ^ m).2 = 1; apply Multiplicative.toAdd.injective; simp [hσ2], fun g => by
      have hrem (r : Fin m) : (σ ^ (r : ℕ))⁻¹ * g ∈ H ↔ r = ⟨g.2.toAdd.val, ZMod.val_lt _⟩ := by
        change ((σ ^ (r : ℕ))⁻¹ * g).2 = 1 ↔ _
        rw [Prod.snd_mul, Prod.snd_inv, inv_mul_eq_one,
          ← Multiplicative.toAdd.injective.eq_iff, hσ2]
        exact ⟨fun h => Fin.ext (by dsimp; rw [← h, ZMod.val_natCast_of_lt r.2]),
          fun h => by rw [h, ZMod.natCast_zmod_val]⟩
      exact ⟨⟨g.2.toAdd.val, ZMod.val_lt _⟩, (hrem _).mpr rfl, fun r hr => (hrem r).mp hr⟩⟩
  let ρH : Representation K H (Fin 3 → K) :=
    (orthFinThreeRep K).comp ((MonoidHom.fst _ _).comp H.subtype)
  have hsplitH : Module.IsSchurSplit K K[H] ρH.asModule := (isSchurSplit_asModule_iff _).mpr <|
    let ⟨a, b, c⟩ := (isSchurSplit_asModule_iff _).mp (orthFinThreeRep_isSchurSplit K)
    ⟨a, fun S hS => b S fun g => hS ⟨(g, 1), rfl⟩, fun u hu => c u fun g => hu ⟨(g, 1), rfl⟩⟩
  let A : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofLinearMap ((2 : K) • LinearMap.id)
    ((2⁻¹ : K) • LinearMap.id) (by ext v; simp) (by ext v; simp)
  have hA : ∀ h : H, A.toLinearMap ∘ₗ ρH h =
      ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ A.toLinearMap := fun h =>
    LinearMap.ext fun v => by
      simp [A, ρH, σ, show (σ * (h : G) * σ⁻¹).1 = h.1.1 by
        change (1 : Matrix.orthogonalGroup (Fin 3) ℚ) * h.1.1 * 1⁻¹ = _; simp]
  obtain ⟨ρ, α, hcompH, hρσ, hsplitG, _⟩ := exists_cyclicDescentRep hd ρH hsplitH A hA
  have hαm_ne : α ^ m ≠ 1 := fun h1 => by
    have hH : ρ (σ ^ m) = 1 := (DFunLike.congr_fun hcompH ⟨σ ^ m, hd.pow_mem⟩).trans
      (by simp [ρH, show (σ ^ m).1 = 1 from by
        change (MonoidHom.fst _ _) (σ ^ m) = 1; rw [map_pow]; simp [σ]])
    have hpow : (1 : Module.End K (Fin 3 → K)) = (2 : K) ^ m • 1 := by
      conv_lhs => rw [← hH]
      rw [map_pow, hρσ, smul_pow, show A.toLinearMap ^ m = (2 : K) ^ m • 1 by
          change ((2 : K) • (1 : Module.End K (Fin 3 → K))) ^ m = _; rw [smul_pow, one_pow],
        smul_smul, inv_pow, show (α : K) ^ m = 1 from congrArg Units.val h1, inv_one, one_mul]
    have h2n : ((2 ^ m : ℕ) : K) = ((1 : ℕ) : K) := by
      simpa using (congrFun (LinearMap.congr_fun hpow (Pi.single 0 1)) 0).symm
    have : 2 ^ m = 1 := Nat.cast_injective h2n
    have : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm); omega
  let χ : G →* Kˣ := ⟨⟨fun g => ω ^ g.2.toAdd.val, by simp⟩, fun a b => by
    change ω ^ (a.2.toAdd + b.2.toAdd).val = ω ^ a.2.toAdd.val * ω ^ b.2.toAdd.val
    rw [← pow_add, ZMod.val_add]; conv_rhs =>
      rw [← Nat.mod_add_div (a.2.toAdd.val + b.2.toAdd.val) m, pow_add, pow_mul, hωm, one_pow,
        mul_one]⟩
  have hχH (h : H) : χ h = 1 := by change ω ^ h.1.2.toAdd.val = 1; simp [show h.1.2 = 1 from h.2]
  have hχσ : χ σ = ω := by
    have : Fact (1 < m) := ⟨lt_of_le_of_ne hm fun h => by subst h; exact hωne (by simpa using hωm)⟩
    change ω ^ (1 : ZMod m).val = ω; rw [ZMod.val_one, pow_one]
  have htr_ne : trace K (Fin 3 → K) (ρ σ) ≠ 0 := by
    rw [hρσ, show A.toLinearMap = (2 : K) • LinearMap.id from rfl, smul_smul, LinearMap.map_smul,
      LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero α)) (by norm_num)) (by norm_num)
  have hneIso := isEmpty_equiv_charTwist_of_ne_on_quotient ρ (by rw [hcompH]; exact hsplitH)
    (χ₁ := 1) (fun _ => rfl) hχH (fun h => hωne <| hχσ.symm.trans (DFunLike.congr_fun h σ).symm)
  exact ⟨H, σ, ρH, ρ, A, α, ω, χ, σ, 1, hd, hcompH, hsplitH, hsplitG, hA, hρσ, hαm_ne,
    ⟨hωm, hωne⟩, hχH, hχσ, by rwa [Representation.charTwist_one] at hneIso, (mul_one σ).symm,
    htr_ne, (cyclicDescent_pin_twist_of_inert_trace hd ρ (h₀ := (1 : H)) (mul_one σ).symm htr_ne
      (fun g => trace K (Fin 3 → K) (charTwist χ ρ g)) hχH rfl).2⟩
/-- **Quadratic (`m = 2`) Non-Abelian Cyclic Descent Witness.** -/
private theorem cyclicDescent_quadratic_witness :
    let K := AlgebraicClosure ℚ; let G := Matrix.orthogonalGroup (Fin 3) ℚ × Multiplicative (ZMod 2)
    ∃ (H : Subgroup G) (σ : G) (ρH : Representation K H (Fin 3 → K))
      (ρ : Representation K G (Fin 3 → K)) (A : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (α : Kˣ)
      (ω : Kˣ) (χ : G →* Kˣ) (g₀ : G) (h₀ : H) (hd : HasCyclicCosetDecomp H 2 σ),
      ρ.comp H.subtype = ρH ∧ Module.IsSchurSplit K K[H] ρH.asModule ∧
      Module.IsSchurSplit K K[G] ρ.asModule ∧
      (∀ h : H, A.toLinearMap ∘ₗ ρH h =
        ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ A.toLinearMap) ∧
      ρ σ = (α⁻¹ : K) • A.toLinearMap ∧ (α ^ 2 ≠ 1) ∧ (ω ^ 2 = 1 ∧ ω ≠ 1) ∧
      (∀ h : H, χ h = 1) ∧ χ σ = ω ∧ IsEmpty (ρ.Equiv (charTwist χ ρ)) ∧
      g₀ = σ * (h₀ : G) ∧ trace K (Fin 3 → K) (ρ g₀) ≠ 0 ∧
      (∀ χ' : G →* Kˣ, (∀ h : H, χ' h = 1) →
        trace K (Fin 3 → K) (charTwist χ' ρ g₀) = trace K (Fin 3 → K) (charTwist χ ρ g₀) →
          χ' = χ) :=
  cyclicDescent_orth_int_witness 2 (by decide) (-1) (by simp)
    (by intro h; have := congrArg Units.val h; norm_num at this)
/-- **Cubic (`m = 3`) Non-Abelian Cyclic Descent Witness.** -/
private theorem cyclicDescent_cubic_witness :
    let K := AlgebraicClosure ℚ; let G := Matrix.orthogonalGroup (Fin 3) ℚ × Multiplicative (ZMod 3)
    ∃ (H : Subgroup G) (σ : G) (ρH : Representation K H (Fin 3 → K))
      (ρ : Representation K G (Fin 3 → K)) (A : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (α : Kˣ)
      (ω : Kˣ) (χ : G →* Kˣ) (g₀ : G) (h₀ : H) (hd : HasCyclicCosetDecomp H 3 σ),
      ρ.comp H.subtype = ρH ∧ Module.IsSchurSplit K K[H] ρH.asModule ∧
      Module.IsSchurSplit K K[G] ρ.asModule ∧
      (∀ h : H, A.toLinearMap ∘ₗ ρH h =
        ρH ⟨σ * (h : G) * σ⁻¹, hd.normal.conj_mem _ h.2 σ⟩ ∘ₗ A.toLinearMap) ∧
      ρ σ = (α⁻¹ : K) • A.toLinearMap ∧ (α ^ 3 ≠ 1) ∧ (ω ^ 3 = 1 ∧ ω ≠ 1) ∧
      (∀ h : H, χ h = 1) ∧ χ σ = ω ∧ IsEmpty (ρ.Equiv (charTwist χ ρ)) ∧
      g₀ = σ * (h₀ : G) ∧ trace K (Fin 3 → K) (ρ g₀) ≠ 0 ∧
      (∀ χ' : G →* Kˣ, (∀ h : H, χ' h = 1) →
        trace K (Fin 3 → K) (charTwist χ' ρ g₀) = trace K (Fin 3 → K) (charTwist χ ρ g₀) →
          χ' = χ) := by
  let K := AlgebraicClosure ℚ; let P : K[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  obtain ⟨ω0, hω0⟩ := IsAlgClosed.exists_root P fun h0 => by
    have h2 : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h0]; norm_num)
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at h2
  have hωeq : ω0 ^ 2 + ω0 + 1 = 0 := by simpa [P] using hω0
  exact cyclicDescent_orth_int_witness 3 (by decide)
    (Units.mk0 ω0 fun h0 => by rw [h0] at hωeq; norm_num at hωeq)
    (Units.ext (by change ω0 ^ 3 = 1; linear_combination (ω0 - 1) * hωeq))
    (fun h => by have h1 : ω0 = 1 := congrArg Units.val h; rw [h1] at hωeq; norm_num at hωeq)
/-! ### Section 2: Artin's Induction Theorem and Finite-Index Induced Representations -/
/-- Character value of `Ind_C^Γ (1_C)` at `g : Γ`, equal to `#{x : Γ ⧸ C | g • x = x}`. -/
noncomputable def indTrivChar {Γ : Type*} [Group Γ]
    (C : Subgroup Γ) (g : Γ) : ℤ := (Nat.card {x : Γ ⧸ C // g • x = x} : ℤ)
/-- Exact counting identity `|C| * indTrivChar C g = #{γ : Γ | γ * g * γ⁻¹ ∈ C}`. -/
theorem card_mul_indTrivChar {Γ : Type*} [Group Γ] (C : Subgroup Γ)
    (g : Γ) : (Nat.card C : ℤ) * indTrivChar C g = (Nat.card {γ : Γ // γ * g * γ⁻¹ ∈ C} : ℤ) := by
  classical
  unfold indTrivChar
  have hfix (γ : Γ) : g • (QuotientGroup.mk γ : Γ ⧸ C) = QuotientGroup.mk γ ↔ γ⁻¹ * g * γ ∈ C := by
    change (QuotientGroup.mk (g * γ) : Γ ⧸ C) = QuotientGroup.mk γ ↔ _
    rw [QuotientGroup.eq, show (g * γ)⁻¹ * γ = (γ⁻¹ * g * γ)⁻¹ by group, Subgroup.inv_mem_iff]
  have hmk (x : Γ ⧸ C) (c : C) : (QuotientGroup.mk (Quotient.out x * (c : Γ)) : Γ ⧸ C) = x := by
    (conv_rhs => rw [← Quotient.out_eq x]); rw [QuotientGroup.eq]; simp [mul_assoc]
  let e : {γ : Γ // γ * g * γ⁻¹ ∈ C} ≃ {x : Γ ⧸ C // g • x = x} × C :=
    (⟨fun ⟨γ, h⟩ => ⟨γ⁻¹, by simpa using h⟩, fun ⟨γ, h⟩ => ⟨γ⁻¹, by simpa using h⟩,
      fun ⟨_, _⟩ => by ext; simp, fun ⟨_, _⟩ => by ext; simp⟩ :
        {γ : Γ // γ * g * γ⁻¹ ∈ C} ≃ {γ : Γ // γ⁻¹ * g * γ ∈ C}).trans
      ⟨fun ⟨γ, hγ⟩ => (⟨QuotientGroup.mk γ, (hfix γ).mpr hγ⟩,
          ⟨(Quotient.out (QuotientGroup.mk γ : Γ ⧸ C))⁻¹ * γ,
            QuotientGroup.eq.mp (Quotient.out_eq _)⟩),
        fun ⟨⟨x, hx⟩, c⟩ => ⟨Quotient.out x * c, (hfix _).mp (by rw [hmk]; exact hx)⟩,
        fun ⟨_, _⟩ => by ext; simp, fun ⟨⟨_, _⟩, _⟩ => by ext <;> simp [hmk]⟩
  rw [Nat.card_congr e, Nat.card_prod]; push_cast; ring
/-- **Artin's Induction Theorem.** -/
theorem artin_induction_trivial_char (Γ : Type*) [Group Γ] [Fintype Γ] :
    ∃ c : Subgroup Γ → ℤ, (∀ C : Subgroup Γ, c C ≠ 0 → IsCyclic C) ∧
      ∀ g : Γ, (Fintype.card Γ : ℤ) = ∑ C : Subgroup Γ, c C * indTrivChar C g := by
  classical
  let F (C : Subgroup Γ) (g : Γ) := univ.filter fun γ : Γ => Subgroup.zpowers (γ * g * γ⁻¹) = C
  let φ (C : Subgroup Γ) (g : Γ) : ℤ := ((F C g).card : ℤ)
  have hdisj (S : Finset (Subgroup Γ)) (g : Γ) :
      (S : Set (Subgroup Γ)).PairwiseDisjoint (F · g) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hsum_all (g : Γ) : ∑ C ∈ univ.filter (fun C : Subgroup Γ => IsCyclic C), φ C g =
      (Fintype.card Γ : ℤ) := by
    have hnat : ∑ C ∈ univ.filter (fun C : Subgroup Γ => IsCyclic C), (F C g).card =
        Fintype.card Γ := (Finset.card_biUnion (hdisj _ g)).symm.trans <|
      (congrArg Finset.card <| Finset.ext fun γ => by
        simp only [F, Finset.mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨Subgroup.zpowers (γ * g * γ⁻¹), inferInstance, rfl⟩).trans card_univ
    simp only [φ, ← Nat.cast_sum]; exact congrArg (Nat.cast (R := ℤ)) hnat
  have hsum_le (H : Subgroup Γ) (g : Γ) : (Nat.card H : ℤ) * indTrivChar H g =
      ∑ C ∈ univ.filter (fun C : Subgroup Γ => IsCyclic C ∧ C ≤ H), φ C g := by
    rw [card_mul_indTrivChar H g, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [φ, ← Nat.cast_sum]
    exact congrArg (Nat.cast (R := ℤ)) <| (congrArg Finset.card <| Finset.ext fun γ => by
      simp only [F, Finset.mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨_, ⟨inferInstance, Subgroup.zpowers_le.mpr h⟩, rfl⟩,
        fun ⟨_, ⟨_, hCH⟩, h⟩ => hCH (h ▸ Subgroup.mem_zpowers _)⟩).trans
      (Finset.card_biUnion (hdisj _ g))
  have hstep : ∀ (N : ℕ) (H : Subgroup Γ), IsCyclic H → Nat.card H ≤ N →
      ∃ w : Subgroup Γ → ℤ, (∀ C, w C ≠ 0 → IsCyclic C ∧ C ≤ H) ∧
        ∀ g : Γ, φ H g = ∑ C : Subgroup Γ, w C * indTrivChar C g := fun N => by
    induction N with
    | zero => intro H _ hc; exact absurd hc (by have := Nat.card_pos (α := H); omega)
    | succ N ih =>
      intro H hHcyc hcard; let ltS := univ.filter fun C : Subgroup Γ => IsCyclic C ∧ C < H
      choose wSub hwS hwE using fun C : ltS => ih C.1 (mem_filter.mp C.2).2.1 (by
        have : Nat.card C.1 < Nat.card H := by
          simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using Finset.card_lt_card
            (Set.toFinset_ssubset_toFinset.mpr (mem_filter.mp C.2).2.2)
        omega)
      let w (D : Subgroup Γ) : ℤ := (if D = H then (Nat.card H : ℤ) else 0) - ∑ C : ltS, wSub C D
      refine ⟨w, fun D hD => ?_, fun g => ?_⟩
      · by_cases hDH : D = H; · subst hDH; exact ⟨hHcyc, le_rfl⟩
        simp only [w, hDH, ↓reduceIte, zero_sub, neg_ne_zero] at hD
        obtain ⟨C, _, hCD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
        exact ⟨(hwS C D hCD).1, (hwS C D hCD).2.trans (mem_filter.mp C.2).2.2.le⟩
      · have hsp : univ.filter (fun C : Subgroup Γ => IsCyclic C ∧ C ≤ H) = insert H ltS :=
          Finset.ext fun C => by
            simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, ltS]
            exact ⟨fun ⟨hc, hle⟩ => hle.eq_or_lt.imp id fun h => ⟨hc, h⟩,
              fun h => h.elim (fun e => by subst e; exact ⟨hHcyc, le_rfl⟩)
                fun ⟨hc, hl⟩ => ⟨hc, hl.le⟩⟩
        have hφ : φ H g = (Nat.card H : ℤ) * indTrivChar H g - ∑ C ∈ ltS, φ C g := by
          have h1 := hsum_le H g; rw [hsp, Finset.sum_insert (by simp [ltS])] at h1; linarith
        rw [hφ, show ∑ D : Subgroup Γ, w D * indTrivChar D g = (Nat.card H : ℤ) * indTrivChar H g -
            ∑ C : ltS, ∑ D : Subgroup Γ, wSub C D * indTrivChar D g by
          simp only [w, sub_mul, sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
            ↓reduceIte, sum_mul]; congr 1; rw [sum_comm]]
        congr 1; rw [← Finset.sum_attach ltS]; exact sum_congr rfl fun C _ => hwE C g
  let cycS := univ.filter fun C : Subgroup Γ => IsCyclic C
  choose wC hwS hwE using fun C : cycS => hstep (Nat.card C.1) C.1 (mem_filter.mp C.2).2 le_rfl
  refine ⟨fun D => ∑ C : cycS, wC C D, fun D hD =>
      let ⟨C, _, hCD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD; (hwS C D hCD).1, fun g => ?_⟩
  rw [← hsum_all g, ← Finset.sum_attach cycS, sum_congr rfl fun C _ => hwE C g, sum_comm]
  exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
private theorem indRep_mem {G : Type*} [Group G] {U : Subgroup G} (s : G ⧸ U → G)
    (hs : ∀ x : G ⧸ U, QuotientGroup.mk (s x) = x) (g : G) (x : G ⧸ U) :
    (s x)⁻¹ * g * s (g⁻¹ • x) ∈ U := by
  simpa [mul_assoc] using QuotientGroup.eq.mp <| show QuotientGroup.mk (s x) =
    QuotientGroup.mk (g * s (g⁻¹ • x)) from
      (hs x).trans ((smul_inv_smul g x).symm.trans (congrArg (g • ·) (hs (g⁻¹ • x)).symm))
section IndRepSec
variable {K G V : Type*} [CommRing K] [Group G] [AddCommGroup V] [Module K V]
  {U : Subgroup G} (s : G ⧸ U → G) (hs : ∀ x : G ⧸ U, QuotientGroup.mk (s x) = x)
/-- Finite-index induced representation `Ind_U^G (ρU)` acting on `(G ⧸ U) → V`. -/
def indRep (ρU : Representation K U V) : Representation K G ((G ⧸ U) → V) :=
  ⟨⟨fun g => ⟨⟨fun f x => ρU ⟨(s x)⁻¹ * g * s (g⁻¹ • x), indRep_mem s hs g x⟩ (f (g⁻¹ • x)),
      fun _ _ => by ext; simp [map_add]⟩, fun _ _ => by ext; simp [map_smul]⟩, by
    ext f x; change ρU ⟨(s x)⁻¹ * 1 * s ((1 : G)⁻¹ • x), _⟩ (f ((1 : G)⁻¹ • x)) = f x
    rw [show (⟨(s x)⁻¹ * 1 * s ((1 : G)⁻¹ • x), by simp⟩ : U) = 1 by ext; simp, map_one]; simp⟩,
   fun g₁ g₂ => by
    ext f x; simp only [Module.End.mul_eq_comp, comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (⟨(s x)⁻¹ * (g₁ * g₂) * s ((g₁ * g₂)⁻¹ • x), indRep_mem s hs (g₁ * g₂) x⟩ : U) =
        ⟨_, indRep_mem s hs g₁ x⟩ * ⟨_, indRep_mem s hs g₂ (g₁⁻¹ • x)⟩ by
      ext; simp [mul_inv_rev, mul_smul, mul_assoc], map_mul, mul_apply_eq_comp, mul_inv_rev,
        mul_smul]⟩
/-- Evaluation of `indRep` at a group element, function, and coset. -/
theorem indRep_apply (ρU : Representation K U V) (g : G) (f : (G ⧸ U) → V) (x : G ⧸ U) :
    indRep s hs ρU g f x = ρU ⟨(s x)⁻¹ * g * s (g⁻¹ • x), by
      simpa [mul_assoc] using QuotientGroup.eq.mp <| show QuotientGroup.mk (s x) =
        QuotientGroup.mk (g * s (g⁻¹ • x)) from
          (hs x).trans ((smul_inv_smul g x).symm.trans (congrArg (g • ·) (hs (g⁻¹ • x)).symm))⟩
      (f (g⁻¹ • x)) := by rfl
section IndContSec
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V]
  (hUopen : IsOpen (U : Set G)) (ρU : ContinuousRep U K V)
/-- Jointly continuous finite-index induced representation for an open subgroup `U ≤ G`. -/
def indContinuousRep : ContinuousRep G K ((G ⧸ U) → V) :=
  ⟨indRep s hs ρU.toRepresentation, continuous_pi_iff.mpr fun x =>
    continuous_iff_continuousAt.mpr fun ⟨g₀, _⟩ => by
      let y₀ : G ⧸ U := g₀⁻¹ • x; let W : Set G := (fun g => (s x)⁻¹ * g * s y₀) ⁻¹' (U : Set G)
      have hW (g : G) : g ∈ W ↔ g⁻¹ • x = y₀ := by
        change (s x)⁻¹ * g * s y₀ ∈ U ↔ _
        rw [mul_assoc, ← QuotientGroup.eq, hs x, show QuotientGroup.mk (g * s y₀) = g • y₀ by
            change g • (QuotientGroup.mk (s y₀) : G ⧸ U) = g • y₀; rw [hs y₀],
          eq_comm, smul_eq_iff_eq_inv_smul, eq_comm]
      exact (show ContinuousOn (fun p : G × ((G ⧸ U) → V) =>
          indRep s hs ρU.toRepresentation p.1 p.2 x) (W ×ˢ Set.univ) by
        rw [continuousOn_iff_continuous_domRestrict]
        convert ρU.continuous_action.comp ((Continuous.subtype_mk
          ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).mul continuous_const)
          fun p : ↥(W ×ˢ (Set.univ : Set ((G ⧸ U) → V))) => p.2.1).prodMk
          ((continuous_apply y₀).comp (continuous_snd.comp continuous_subtype_val))) using 1
        ext ⟨⟨g, _⟩, ⟨hg, _⟩⟩; have hgx := (hW g).mp hg
        simp only [Set.domRestrict_apply, Function.comp_apply, indRep_apply, hgx]; rfl).continuousAt
        (((hUopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)).prod
          isOpen_univ).mem_nhds ⟨(hW g₀).mpr rfl, trivial⟩)⟩
/-- Evaluation of `indContinuousRep` at a group element, function, and coset. -/
theorem indContinuousRep_apply (g : G) (f : (G ⧸ U) → V) (x : G ⧸ U) :
    indContinuousRep s hs hUopen ρU g f x = indRep s hs ρU.toRepresentation g f x := by rfl
end IndContSec
end IndRepSec
/-- **Frobenius Induced Trace Formula.** -/
theorem trace_indRep {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : Subgroup G} [Fintype (G ⧸ U)]
    (s : G ⧸ U → G) (hs : ∀ x : G ⧸ U, QuotientGroup.mk (s x) = x)
    (ρU : Representation K U V) (g : G) [DecidablePred fun x : G ⧸ U => (s x)⁻¹ * g * s x ∈ U] :
    trace K ((G ⧸ U) → V) (indRep s hs ρU g) =
      ∑ x ∈ univ.filter (fun x : G ⧸ U => (s x)⁻¹ * g * s x ∈ U),
        if hx : (s x)⁻¹ * g * s x ∈ U then trace K V (ρU ⟨(s x)⁻¹ * g * s x, hx⟩) else 0 := by
  classical
  let b := Module.finBasis K V; let B := Pi.basis (fun _ : G ⧸ U => b)
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace]
  change ∑ p : (_ : G ⧸ U) × Fin (Module.finrank K V), _ = _
  rw [Fintype.sum_sigma, sum_filter]; refine sum_congr rfl fun x _ => ?_
  have hfix : g⁻¹ • x = x ↔ (s x)⁻¹ * g * s x ∈ U := by
    rw [inv_smul_eq_iff]; conv_lhs => rw [← hs x]
    change QuotientGroup.mk (s x) = QuotientGroup.mk (g * s x) ↔ _; rw [QuotientGroup.eq, mul_assoc]
  by_cases hx : (s x)⁻¹ * g * s x ∈ U
  · simp only [hx, ↓reduceDIte, ↓reduceIte]; rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
    exact sum_congr rfl fun _ _ => by simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, B,
      Pi.basis_apply, Pi.basis_repr, indRep_apply, hfix.mpr hx, Pi.single_eq_same]
  · simp only [hx, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ => by
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, B, Pi.basis_apply, Pi.basis_repr,
        indRep_apply, Pi.single_eq_of_ne (fun h : g⁻¹ • x = x => hx (hfix.mp h)), map_zero,
        Finsupp.zero_apply]
section Semisimplicity
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
private theorem isSemisimple_iff_exists_proj (ρ : Representation K G V) :
    ρ.IsSemisimpleRepresentation ↔ ∀ S : Submodule K V, (∀ g : G, ∀ v ∈ S, ρ g v ∈ S) →
      ∃ P : Module.End K V, (∀ v, P v ∈ S) ∧ (∀ v ∈ S, P v = v) ∧
        (∀ g : G, P ∘ₗ ρ g = ρ g ∘ₗ P) := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, isSemisimpleModule_iff,
    complementedLattice_iff]
  let eE := Representation.IntertwiningMap.equivAlgEnd ρ
  constructor
  · intro hc S hS; let W : Subrepresentation ρ := ⟨S, fun g _ hv => hS g _ hv⟩
    obtain ⟨TM, hT⟩ := hc W.asSubmodule; let pM : Module.End K[G] ρ.asModule :=
      W.asSubmodule.subtype.comp (Submodule.projectionOnto _ TM hT)
    exact ⟨(eE.symm pM).toLinearMap, fun v => (Submodule.projectionOnto W.asSubmodule TM hT v).2,
      fun v hv => congrArg Subtype.val (Submodule.projectionOnto_apply_left hT ⟨v, hv⟩),
      (eE.symm pM).isIntertwining'⟩
  · intro hp SM; let W := Subrepresentation.ofSubmodule' SM
    obtain ⟨P, hPm, hPf, hPc⟩ := hp W.toSubmodule fun g _ hv => W.apply_mem_toSubmodule g hv
    refine ⟨(⟨LinearMap.ker P, fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; simpa [hv] using LinearMap.congr_fun (hPc g) v⟩
        : Subrepresentation ρ).asSubmodule,
      disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hS, hT⟩ =>
        (mem_bot K[G]).mpr <| (hPf x hS).symm.trans hT),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => by
        let y : ρ.asModule := ρ.asModuleEquiv.symm (P (ρ.asModuleEquiv x))
        rw [show x = y + (x - y) by abel]
        exact Submodule.add_mem_sup (hPm (ρ.asModuleEquiv x)) (by
          change P (ρ.asModuleEquiv (x - y)) = 0
          rw [map_sub, map_sub, apply_symm_apply, hPf _ (hPm _), sub_self]))⟩
private theorem isSemisimple_comp_normal [FiniteDimensional K V] {N : Subgroup G} [N.Normal]
    {ρ : Representation K G V} (hss : ρ.IsSemisimpleRepresentation) :
    IsSemisimpleRepresentation (ρ.comp N.subtype) := by
  let ρN : Representation K N V := ρ.comp N.subtype
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let inc (W : {W : Subrepresentation ρ // IsAtom W}) :
      (asModule (W.1.toRepresentation.comp N.subtype)) →ₗ[K[N]] ρN.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule _ ρN
      ⟨W.1.toSubmodule.subtype, fun _ => rfl⟩
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun W => (inc W).range)
    (fun W => have := Representation.isIrreducible_toRepresentation_of_isAtom W.2
      have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
        (Representation.isSemisimpleRepresentation_comp_subtype (N := N) W.1.toRepresentation)
      IsSemisimpleModule.of_surjective _ (LinearMap.surjective_rangeRestrict _))
    (eq_top_iff.mpr fun x _ => ?_)
  let fIdx (M : {M : Submodule K[G] ρ.asModule // IsSimpleModule K[G] M}) := M.1
  have hmem : ∀ z ∈ ⨆ M, fIdx M, ρN.asModuleEquiv.symm (ρ.asModuleEquiv z) ∈ ⨆ W, (inc W).range :=
    fun z hz => Submodule.iSup_induction
      (motive := fun z => ρN.asModuleEquiv.symm (ρ.asModuleEquiv z) ∈ ⨆ W, (inc W).range) fIdx hz
      (fun M y hy => mem_iSup_of_mem ⟨Subrepresentation.ofSubmodule' M.1,
        Subrepresentation.isSimpleModule_asSubmodule_iff.mp
          (((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).apply_symm_apply M.1)
            ▸ M.2)⟩ ⟨⟨y, hy⟩, rfl⟩)
      (by simp) fun _ _ ha hb => by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  simpa using hmem (ρ.asModuleEquiv.symm (ρN.asModuleEquiv x))
    (((sSup_eq_iSup' {M : Submodule K[G] ρ.asModule | IsSimpleModule K[G] M}).symm.trans
      (IsSemisimpleModule.sSup_simples_eq_top K[G] ρ.asModule)) ▸ mem_top)
private theorem isSemisimple_of_comp_finiteIndex [CharZero K] {N : Subgroup G} [Finite (G ⧸ N)]
    {ρ : Representation K G V} (hssN : IsSemisimpleRepresentation (ρ.comp N.subtype)) :
    ρ.IsSemisimpleRepresentation := by
  classical
  have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N); rw [isSemisimple_iff_exists_proj]; intro S hS
  obtain ⟨p, hpmem, hpfix, hpcomm⟩ :=
    (isSemisimple_iff_exists_proj (ρ.comp N.subtype)).mp hssN S fun n => hS n.1
  let s : G ⧸ N → G := Quotient.out
  have hcard : (Fintype.card (G ⧸ N) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card (G ⧸ N) : K)⁻¹ • ∑ x : G ⧸ N, ρ (s x) ∘ₗ p ∘ₗ ρ (s x)⁻¹,
    fun v => by simp only [LinearMap.smul_apply, LinearMap.sum_apply, comp_apply]
                exact S.smul_mem _ (S.sum_mem fun x _ => hS (s x) _ (hpmem _)),
    fun v hv => by simp only [LinearMap.smul_apply, LinearMap.sum_apply, comp_apply,
      show ∀ x : G ⧸ N, ρ (s x) (p (ρ (s x)⁻¹ v)) = v from fun x => by
        rw [hpfix _ (hS (s x)⁻¹ v hv), rep_mul_inv_apply],
      sum_const, card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul],
    fun g => LinearMap.ext fun v => ?_⟩
  simp only [comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; congr 1
  rw [← Equiv.sum_comp (MulAction.toPerm g : G ⧸ N ≃ G ⧸ N)]; refine sum_congr rfl fun x _ => ?_
  let n : N := ⟨(s (g • x))⁻¹ * g * s x, by
    simpa [inv_smul_smul] using indRep_mem s Quotient.out_eq g (g • x)⟩
  conv_rhs => rw [← mul_apply_eq_comp, ← map_mul,
    show g * s x = s (g • x) * (n : G) by simp [n, mul_assoc], map_mul, mul_apply_eq_comp]
  congr 1; have hpn : p (ρ n.1 (ρ (s x)⁻¹ v)) = ρ n.1 (p (ρ (s x)⁻¹ v)) :=
    LinearMap.congr_fun (hpcomm n) (ρ (s x)⁻¹ v)
  rw [← hpn]; congr 1; change (ρ (s (g • x))⁻¹ * ρ g) v = (ρ (n : G) * ρ (s x)⁻¹) v
  rw [← map_mul, ← map_mul]; congr 2; simp [n, mul_assoc]
/-- **Semisimplicity of Finite-Index Induced Representations (Char 0).** -/
theorem isSemisimple_indRep [CharZero K] [FiniteDimensional K V] {U : Subgroup G} [Finite (G ⧸ U)]
    (s : G ⧸ U → G) (hs : ∀ x : G ⧸ U, QuotientGroup.mk (s x) = x)
    {ρU : Representation K U V} (hss : ρU.IsSemisimpleRepresentation) :
    (indRep s hs ρU).IsSemisimpleRepresentation := by
  classical
  let N := U.normalCore; let NU := N.subgroupOf U
  have hNnorm := U.normalCore_normal; have hNle := U.normalCore_le; have : Finite (G ⧸ N) := by
    rw [show N = (MulAction.toPermHom G (G ⧸ U)).ker from U.normalCore_eq_ker]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective _)
  refine isSemisimple_of_comp_finiteIndex (N := N) ?_
  have : NU.Normal := ⟨fun n hn u => hNnorm.conj_mem n.1 hn u.1⟩
  have hssNU := isSemisimple_comp_normal (N := NU) hss
  let ρx (x : G ⧸ U) : Representation K N V :=
    ⟨⟨fun n => ρU ⟨(s x)⁻¹ * n.1 * s x, hNle (hNnorm.conj_mem' n.1 n.2 (s x))⟩,
      (congrArg ρU (Subtype.ext (by simp))).trans (map_one ρU)⟩,
      fun _ _ => by rw [← map_mul]; exact congrArg ρU (Subtype.ext (by simp [mul_assoc]))⟩
  have hss_pi (x : G ⧸ U) : IsSemisimpleModule K[N] (ρx x).asModule := by
    rw [← isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, isSemisimple_iff_exists_proj]
    intro S hS; obtain ⟨P, hPm, hPf, hPc⟩ := (isSemisimple_iff_exists_proj (ρU.comp NU.subtype)).mp
      hssNU S fun ⟨⟨n, hnU⟩, hnN⟩ v hv => by
        let n' : N := ⟨s x * n * (s x)⁻¹, hNnorm.conj_mem n hnN (s x)⟩
        simpa [ρx, show (⟨(s x)⁻¹ * n'.1 * s x, _⟩ : U) = ⟨n, hnU⟩ by ext; simp [n', mul_assoc]]
          using hS n' v hv
    exact ⟨P, hPm, hPf, fun n => hPc ⟨⟨_, hNle (hNnorm.conj_mem' n.1 n.2 (s x))⟩,
      hNnorm.conj_mem' n.1 n.2 (s x)⟩⟩
  have hrep_eq : (indRep s hs ρU).comp N.subtype = piRep (fun _ : G ⧸ U => V) ρx :=
    MonoidHom.ext fun n => LinearMap.ext fun f => funext fun x => by
      have hfix : (n : G)⁻¹ • x = x := inv_smul_eq_iff.mpr <| by
        rw [← hs x]; change QuotientGroup.mk (s x) = QuotientGroup.mk ((n : G) * s x)
        rw [QuotientGroup.eq, ← mul_assoc]; exact hNle (hNnorm.conj_mem' n.1 n.2 (s x))
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, indRep_apply, hfix]; rfl
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, hrep_eq]
  exact (LinearEquiv.isSemisimpleModule_iff (piAsModuleEquiv (fun _ : G ⧸ U => V) ρx)).mpr
    (isSemisimpleModule_pi _ hss_pi)
private theorem isSemisimple_comp_of_normal_le [CharZero K] [FiniteDimensional K V]
    {N U : Subgroup G} [N.Normal] [Finite (G ⧸ N)] (hNU : N ≤ U) {ρ : Representation K G V}
    (hss : ρ.IsSemisimpleRepresentation) : IsSemisimpleRepresentation (ρ.comp U.subtype) := by
  let NU := N.subgroupOf U; have : Finite (U ⧸ NU) := Finite.of_injective
    (Quotient.lift (fun u : U => (QuotientGroup.mk (u : G) : G ⧸ N)) fun _ _ hab =>
      QuotientGroup.eq.mpr ((leftRel_apply (s := NU)).mp hab)) fun a b hab => by
        induction a using QuotientGroup.induction_on with | H a =>
        induction b using QuotientGroup.induction_on with | H b =>
        exact QuotientGroup.eq.mpr ((QuotientGroup.eq (s := N)).mp hab)
  refine isSemisimple_of_comp_finiteIndex (N := NU) ?_
  have hssN := isSemisimple_comp_normal (N := N) hss
  rw [isSemisimple_iff_exists_proj] at hssN ⊢; intro S hS
  obtain ⟨P, hPm, hPf, hPc⟩ := hssN S fun n => hS ⟨⟨n.1, hNU n.2⟩, n.2⟩
  exact ⟨P, hPm, hPf, fun ⟨⟨n, _⟩, hnN⟩ => hPc ⟨n, hnN⟩⟩
end Semisimplicity
/-! ### Section 3: Artin and Brauer Base-Change Descent -/
/-- Induced linear character `Ind_H^Γ (ψ)` on a finite group `Γ`. -/
noncomputable def indChar {K Γ : Type*} [Field K] [Group Γ] (H : Subgroup Γ) (ψ : H →* Kˣ)
    (γ : Γ) : K :=
  trace K ((Γ ⧸ H) → K) (indRep Quotient.out Quotient.out_eq (Representation.ofLinearCharacter ψ) γ)
/-- When `ψ = 1`, `indChar H 1 γ` equals `(indTrivChar H γ : K)`. -/
@[simp] theorem indChar_one {K Γ : Type*} [Field K] [Group Γ] [Finite Γ] (H : Subgroup Γ)
    (γ : Γ) : indChar H (1 : H →* Kˣ) γ = (indTrivChar H γ : K) := by
  classical
  let : Fintype Γ := Fintype.ofFinite Γ; unfold indChar indTrivChar
  rw [trace_indRep, sum_congr rfl fun x hx => by
      have hx' := (mem_filter.mp hx).2; simp only [hx', ↓reduceDIte]
      rw [show ofLinearCharacter (1 : H →* Kˣ) ⟨_, hx'⟩ = LinearMap.id by ext; simp,
        LinearMap.trace_id, Module.finrank_self, Nat.cast_one],
    sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Int.cast_natCast]
  congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
  have ho : (QuotientGroup.mk (Quotient.out x) : Γ ⧸ H) = x := Quotient.out_eq x
  rw [mul_assoc, ← QuotientGroup.eq, ho, show (QuotientGroup.mk (γ * Quotient.out x) : Γ ⧸ H) =
    γ • x by change γ • (QuotientGroup.mk (Quotient.out x) : Γ ⧸ H) = γ • x; rw [ho], eq_comm]
section PiHelpers
variable {K G ι : Type*} [Field K] [Group G] [TopologicalSpace G]
  (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, TopologicalSpace (M i)]
  (ρ : ∀ i, ContinuousRep G K (M i))
private theorem continuousRepPi_toRep :
    (continuousRepPi M ρ).toRepresentation = piRep M fun i => (ρ i).toRepresentation :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => funext fun _ => by
    simp [piRep, continuousRepPi_apply]
private theorem isSemisimple_continuousRepPi [Finite ι]
    (hss : ∀ i, (ρ i).toRepresentation.IsSemisimpleRepresentation) :
    (continuousRepPi M ρ).toRepresentation.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, continuousRepPi_toRep]
  exact (LinearEquiv.isSemisimpleModule_iff (piAsModuleEquiv M fun i => (ρ i).toRepresentation)).mpr
    (isSemisimpleModule_pi _ fun i =>
      (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp (hss i))
private theorem trace_continuousRepPi [Fintype ι] [∀ i, FiniteDimensional K (M i)] (g : G) :
    trace K (∀ i, M i) (continuousRepPi M ρ g) = ∑ i : ι, trace K (M i) (ρ i g) := by
  classical
  let b (i : ι) := Module.finBasis K (M i); let B := Pi.basis b
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace]
  change ∑ p : (i : ι) × Fin (Module.finrank K (M i)), _ = _; rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.trace_eq_matrix_trace K (b i), Matrix.trace]
    exact sum_congr rfl fun _ _ => by simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, B,
      Pi.basis_apply, Pi.basis_repr, continuousRepPi_apply, Pi.single_eq_same]
end PiHelpers
private theorem trace_lsmul_asModule_single {K G X : Type*} [Field K] [Group G] [AddCommGroup X]
    [Module K X] (ρX : Representation K G X) (g : G) (c : K) :
    LinearMap.trace K ρX.asModule (Algebra.lsmul K K ρX.asModule (single g c)) =
      c * trace K X (ρX g) := by
  rw [show Algebra.lsmul K K ρX.asModule (single g c) =
      ρX.asModuleEquiv.symm.conj (c • ρX g) from
    LinearMap.ext fun x => ρX.asModuleEquiv.injective (asModule_smul_single ρX g c x),
    LinearMap.trace_conj', LinearMap.map_smul, smul_eq_mul]
private theorem revCharpoly_lsmul_of {K G X : Type*} [Field K] [Group G] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] (ρX : Representation K G X) (g : G) :
    revCharpoly (Algebra.lsmul K K ρX.asModule (of K G g)) = revCharpoly (ρX g) := by
  rw [show Algebra.lsmul K K ρX.asModule (of K G g) = ρX.asModuleEquiv.symm.conj (ρX g) from
    LinearMap.ext fun z => ρX.asModuleEquiv.injective (by
      change ρX.asModuleEquiv (of K G g • z) = ρX g (ρX.asModuleEquiv z)
      rw [MonoidAlgebra.of_apply, asModule_smul_single, one_smul]), revCharpoly_eq_of_linearEquiv]
section QuotComap
variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] (H : Subgroup (G ⧸ N))
private def quotComapEquiv : (G ⧸ H.comap (mk' N)) ≃ ((G ⧸ N) ⧸ H) :=
  ⟨Quotient.lift (fun x : G => (QuotientGroup.mk (mk' N x) : (G ⧸ N) ⧸ H)) fun _ _ hab =>
      QuotientGroup.eq.mpr <| by
        simpa [map_mul, map_inv] using (leftRel_apply.mp hab : mk' N _ ∈ H),
   Quotient.lift (Quotient.lift (fun x : G => (QuotientGroup.mk x : G ⧸ _)) fun _ _ hab =>
      QuotientGroup.eq.mpr <| by
        change QuotientGroup.mk (_⁻¹ * _) ∈ H; rw [(eq_one_iff _).mpr (leftRel_apply.mp hab)]
        exact H.one_mem) fun a b hab => by
      induction a using QuotientGroup.induction_on with | H a =>
      induction b using QuotientGroup.induction_on with | H b =>
      exact QuotientGroup.eq.mpr (by simpa [map_mul, map_inv] using
        (leftRel_apply.mp hab : (mk' N a)⁻¹ * mk' N b ∈ H)),
   fun x => by induction x using QuotientGroup.induction_on with | H _ => rfl,
   fun y => by induction y using QuotientGroup.induction_on with | H q =>
      induction q using QuotientGroup.induction_on with | H _ => rfl⟩
private theorem quotComap_mk_out (x : G ⧸ H.comap (mk' N)) :
    QuotientGroup.mk (Quotient.out (Quotient.out (quotComapEquiv H x))) = x :=
  (quotComapEquiv H).injective <| by
    change (QuotientGroup.mk (mk' N _) : (G ⧸ N) ⧸ H) = quotComapEquiv H x
    rw [show mk' N (Quotient.out (Quotient.out (quotComapEquiv H x))) =
      Quotient.out (quotComapEquiv H x) from Quotient.out_eq _]; exact Quotient.out_eq _
end QuotComap
private theorem trace_indRep_lifted_eq {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {N : Subgroup G} [hN : N.Normal] [Finite (G ⧸ N)]
    (H : Subgroup (G ⧸ N)) (ψ : H →* Kˣ) (ρU : Representation K (H.comap (mk' N)) V)
    {n : ℕ} (T : TaylorRouquierPseudotrace K K[G] n)
    (hmatch : ∀ u : H.comap (mk' N), trace K V (ρU u) = T (of K G u)) (g : G) :
    let U := H.comap (mk' N)
    let sU : G ⧸ U → G := fun x => Quotient.out (Quotient.out (quotComapEquiv H x))
    let ψU : U →* Kˣ := ψ.comp (MonoidHom.codRestrict ((mk' N).comp U.subtype) H fun u => u.2)
    trace K ((G ⧸ U) → V) (indRep sU (quotComap_mk_out H) (charTwist ψU ρU) g) =
      indChar H ψ (mk' N g) * T (of K G g) := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  intro U sU ψU; let eQ := quotComapEquiv H; have : Fintype (G ⧸ U) := Fintype.ofEquiv _ eQ.symm
  have hmap (x : G ⧸ U) : mk' N ((sU x)⁻¹ * g * sU x) =
      (Quotient.out (eQ x))⁻¹ * mk' N g * Quotient.out (eQ x) := by
    simp [map_mul, map_inv, show mk' N (sU x) = Quotient.out (eQ x) from Quotient.out_eq _]
  unfold indChar
  rw [trace_indRep, trace_indRep, sum_mul]
  refine sum_bij (fun x _ => eQ x)
    (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; rwa [← hmap])
    (fun _ _ _ _ h => eQ.injective h)
    (fun y hy => ⟨eQ.symm y, by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      change mk' N ((sU (eQ.symm y))⁻¹ * g * sU (eQ.symm y)) ∈ H
      rw [hmap, eQ.apply_symm_apply]; exact hy, eQ.apply_symm_apply y⟩)
    (fun x hx => by
      have hx' := (mem_filter.mp hx).2
      have hy' : (Quotient.out (eQ x))⁻¹ * mk' N g * Quotient.out (eQ x) ∈ H := by rwa [← hmap x]
      simp only [hx', hy', ↓reduceDIte, charTwist_apply, LinearMap.map_smul, smul_eq_mul, hmatch]
      rw [show T (of K G ((sU x)⁻¹ * g * sU x)) = T (of K G g) by
          rw [show of K G ((sU x)⁻¹ * g * sU x) = of K G ((sU x)⁻¹ * g) * of K G (sU x) by
            rw [← map_mul]]
          change T.toLinearMap _ = T.toLinearMap _; rw [T.map_mul_comm, ← map_mul]; simp,
        show trace K K (ofLinearCharacter ψ ⟨_, hy'⟩) = (ψ ⟨_, hy'⟩ : K) by
          rw [show ofLinearCharacter ψ ⟨_, hy'⟩ = (ψ ⟨_, hy'⟩ : K) • LinearMap.id by
            ext; simp [Representation.ofLinearCharacter_apply], LinearMap.map_smul,
            LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one],
        show ψU ⟨_, hx'⟩ = ψ ⟨_, hy'⟩ from congrArg ψ (Subtype.ext (hmap x))])
section DescentMain
variable {K : Type u} {G : Type v} [Field K] [CharZero K] [IsAlgClosed K] [TopologicalSpace K]
  [IsTopologicalRing K] [T2Space K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Subgroup G} [hN : N.Normal] (hNopen : IsOpen (N : Set G)) {S : Set G} (hS : Dense S)
  {n : ℕ} (T : TaylorRouquierPseudotrace K K[G] n)
  (hTcont : Continuous fun g : G => T (of K G g))
include hNopen hS hTcont
section VirtualDescent
variable {ι : Type w'} [Fintype ι] [Finite (G ⧸ N)] (H : ι → Subgroup (G ⧸ N))
  (ψ : ∀ i, H i →* Kˣ) (m : ι → ℤ) (V : ι → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, IsModuleTopology K (V i)]
  (ρH : ∀ i, ContinuousRep ((H i).comap (mk' N)) K (V i))
  (hssH : ∀ i, (ρH i).toRepresentation.IsSemisimpleRepresentation)
  (hmatch : ∀ i (u : (H i).comap (mk' N)), (u : G) ∈ S → trace K (V i) (ρH i u) = T (of K G u))
include hssH hmatch
private theorem virtual_baseChange_descent {a : ℕ} (ha : 1 ≤ a)
    (hdecomp : ∀ γ : G ⧸ N, (a : K) = ∑ i : ι, (m i : K) * indChar (H i) (ψ i) γ) :
    ∃ (W : Type (max w w' v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (_ : TopologicalSpace W) (_ : IsModuleTopology K W) (ρ : ContinuousRep G K W),
      ρ.toRepresentation.IsSemisimpleRepresentation ∧ Module.finrank K W = n ∧
      (∀ g : G, trace K W (ρ g) = T (of K G g)) ∧
      (∀ g : G, (ρ g).charpoly = pseudotraceCharpoly T (of K G g)) ∧
      (∀ i : ι, Nonempty (Representation.Equiv
        (ρ.toRepresentation.comp ((H i).comap (mk' N)).subtype) (ρH i).toRepresentation)) ∧
      (∀ (W' : Type w₃) [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
        [TopologicalSpace W'] [IsModuleTopology K W'] (ρ' : ContinuousRep G K W'),
        ρ'.toRepresentation.IsSemisimpleRepresentation →
        (∀ g ∈ S, trace K W' (ρ' g) = T (of K G g)) → Nonempty (ρ'.Iso ρ)) := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let U (i : ι) : Subgroup G := (H i).comap (mk' N)
  have hUopen (i : ι) : IsOpen (U i : Set G) := isOpen_iff_mem_nhds.mpr fun g hg =>
    Filter.mem_of_superset ((hNopen.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simp : g⁻¹ * g ∈ (N : Set G))) fun x hx => by
        have h1 : mk' N (g⁻¹ * x) = 1 := (eq_one_iff _).mpr hx
        rw [map_mul, map_inv, inv_mul_eq_one] at h1; change mk' N x ∈ H i; rwa [← h1]
  have hUfin (i : ι) : Fintype (G ⧸ U i) := Fintype.ofEquiv _ (quotComapEquiv (H i)).symm
  have hmatch_all (i : ι) (u : U i) : trace K (V i) (ρH i u) = T (of K G u) := by
    have hdense : Dense {u : U i | (u : G) ∈ S} := dense_iff_inter_open.mpr fun W hW ⟨u₀, hm⟩ =>
      let ⟨_, ⟨⟨u', huW, rfl⟩, huS⟩⟩ := hS.inter_open_nonempty _
        ((hUopen i).isOpenMap_subtype_val W hW) ⟨u₀.1, ⟨u₀, hm, rfl⟩⟩; ⟨u', huW, huS⟩
    exact congrFun (Continuous.ext_on hdense (continuous_trace (ρH i))
      (hTcont.comp continuous_subtype_val) (hmatch i)) u
  let ψU (i : ι) : U i →* Kˣ :=
    (ψ i).comp (MonoidHom.codRestrict ((mk' N).comp (U i).subtype) (H i) fun u => u.2)
  let sU (i : ι) : G ⧸ U i → G := fun x => Quotient.out (Quotient.out (quotComapEquiv (H i) x))
  let ρInd (i : ι) : ContinuousRep G K ((G ⧸ U i) → V i) :=
    have : ContinuousSMul K (V i) := IsModuleTopology.toContinuousSMul K (V i)
    indContinuousRep (sU i) (quotComap_mk_out (H i)) (hUopen i) (continuousCharTwist (ψU i)
      (continuous_char_of_open_ker (H := N.subgroupOf (U i))
        (hNopen.preimage continuous_subtype_val) (ψU i) fun ⟨⟨g, hgU⟩, hgN⟩ => by
          change ψ i ⟨mk' N g, hgU⟩ = 1
          rw [show (⟨mk' N g, hgU⟩ : H i) = 1 from Subtype.ext ((eq_one_iff g).mpr hgN), map_one])
      (ρH i))
  have hssInd (i : ι) : (ρInd i).toRepresentation.IsSemisimpleRepresentation := have := hUfin i
    isSemisimple_indRep (sU i) (quotComap_mk_out (H i)) <|
      (isSemisimple_iff_exists_proj _).mpr fun S hS =>
        let ⟨P, hPm, hPf, hPc⟩ := (isSemisimple_iff_exists_proj _).mp (hssH i) S fun g v hv => by
          simpa [continuousCharTwist, charTwist_apply_apply] using S.smul_mem ((ψU i g)⁻¹ : K)
            (hS g v hv)
        ⟨P, hPm, hPf, fun g => LinearMap.ext fun v => by
          simp only [continuousCharTwist, comp_apply, charTwist_apply_apply, map_smul]; congr 1
          exact LinearMap.congr_fun (hPc g) v⟩
  let ιpos := (i : ι) × Fin (m i).toNat; let ιneg := (i : ι) × Fin (-m i).toNat
  let ρpos := continuousRepPi (fun p : ιpos => (G ⧸ U p.1) → V p.1) fun p => ρInd p.1
  let ρneg := continuousRepPi (fun p : ιneg => (G ⧸ U p.1) → V p.1) fun p => ρInd p.1
  have hssPos := isSemisimple_continuousRepPi _ _ fun p : ιpos => hssInd p.1
  have hssNeg := isSemisimple_continuousRepPi _ _ fun p : ιneg => hssInd p.1
  have hfdInd (i : ι) : FiniteDimensional K ((G ⧸ U i) → V i) := have := hUfin i; inferInstance
  have htrDiff (g : G) : trace K _ (ρpos g) - trace K _ (ρneg g) = (a : K) * T (of K G g) := by
    rw [trace_continuousRepPi, trace_continuousRepPi, Fintype.sum_sigma, Fintype.sum_sigma,
      ← sum_sub_distrib, hdecomp (mk' N g), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    change ∑ _ : Fin (m i).toNat, trace K ((G ⧸ U i) → V i) (ρInd i g) -
      ∑ _ : Fin (-m i).toNat, trace K ((G ⧸ U i) → V i) (ρInd i g) = _
    have htrI : trace K ((G ⧸ U i) → V i) (ρInd i g) =
        indChar (H i) (ψ i) (mk' N g) * T (of K G g) :=
      trace_indRep_lifted_eq (H i) (ψ i) (ρH i).toRepresentation T (hmatch_all i) g
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul, ← sub_mul, htrI, ← mul_assoc]
    congr 2; exact_mod_cast (show ((m i).toNat : ℤ) - ((-m i).toNat : ℤ) = m i by omega)
  obtain ⟨VT, _, _, _, _, _, ρT, hdimT, hssTmod, htrT, hchT, _⟩ :=
    taylor_reconstruction_continuous.{u, v, u} T hTcont
  have hssT := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr hssTmod
  let ρTa := continuousRepPi (fun _ : Fin a => VT) fun _ => ρT
  have hssTa := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
    (isSemisimple_continuousRepPi _ _ fun _ : Fin a => hssT)
  have hposMod := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hssPos
  have hnegMod := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hssNeg
  have : IsSemisimpleModule K[G]
      (ρneg.toRepresentation.asModule × ρTa.toRepresentation.asModule) := by
    let qProd : Bool → Submodule K[G]
        (ρneg.toRepresentation.asModule × ρTa.toRepresentation.asModule)
      | true => (LinearMap.inl K[G] _ _).range | false => (LinearMap.inr K[G] _ _).range
    exact isSemisimpleModule_of_isSemisimpleModule_submodule' (p := qProd)
      (fun b => by
        cases b <;> exact IsSemisimpleModule.of_surjective _ (LinearMap.surjective_rangeRestrict _))
      (eq_top_iff.mpr fun ⟨x, y⟩ _ => by
        have h1 : (x, (0 : ρTa.toRepresentation.asModule)) ∈ qProd true := ⟨x, rfl⟩
        have h2 : ((0 : ρneg.toRepresentation.asModule), y) ∈ qProd false := ⟨y, rfl⟩
        simpa using Submodule.add_mem _ (mem_iSup_of_mem true h1) (mem_iSup_of_mem false h2))
  have htrEq : ∀ r : K[G],
      LinearMap.trace K ρpos.toRepresentation.asModule
        (Algebra.lsmul K K ρpos.toRepresentation.asModule r) =
      LinearMap.trace K (ρneg.toRepresentation.asModule × ρTa.toRepresentation.asModule)
        (Algebra.lsmul K K (ρneg.toRepresentation.asModule × ρTa.toRepresentation.asModule) r) :=
    fun r => by
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hx hy => simp [map_add, hx, hy]
      | single g c =>
        conv_rhs => rw [show Algebra.lsmul K K _ (single g c) =
            (Algebra.lsmul K K _ (single g c)).prodMap (Algebra.lsmul K K _ (single g c))
            from LinearMap.ext fun _ => rfl, LinearMap.trace_prodMap']
        rw [trace_lsmul_asModule_single, trace_lsmul_asModule_single, trace_lsmul_asModule_single]
        change c * trace K _ (ρpos g) = c * trace K _ (ρneg g) + c * trace K (Fin a → VT) (ρTa g)
        rw [trace_continuousRepPi (fun _ : Fin a => VT) (fun _ => ρT), sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, htrT g]; linear_combination c * htrDiff g
  obtain ⟨eIso⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := K) (A := K[G])
    ρpos.toRepresentation.asModule
    (ρneg.toRepresentation.asModule × ρTa.toRepresentation.asModule) htrEq
  have hroot_eq (x : K[G]) : revCharpoly (Algebra.lsmul K K ρpos.toRepresentation.asModule x) =
      revCharpoly (Algebra.lsmul K K ρneg.toRepresentation.asModule x) *
        revCharpoly (Algebra.lsmul K K ρT.toRepresentation.asModule x) ^ a := by
    have hTa : ρTa.toRepresentation.asModule ≃ₗ[K[G]] (Fin a → ρT.toRepresentation.asModule) :=
      (continuousRepPi_toRep (fun _ : Fin a => VT) (fun _ => ρT)).symm ▸
        piAsModuleEquiv (fun _ : Fin a => VT) fun _ => ρT.toRepresentation
    rw [revCharpoly_lsmul_congr eIso x, revCharpoly_lsmul_prod, revCharpoly_lsmul_congr hTa x,
      revCharpoly_pi, Finset.prod_const, card_univ, Fintype.card_fin]
  obtain ⟨W, _, _, _, _, _, ρW, hssW, _, _, hrevPin, _⟩ :=
    exists_unique_continuous_semisimple_root.{u, v, _, _, u} ρpos ρneg hssPos hS ha
      (fun x => ⟨revCharpoly (Algebra.lsmul K K ρT.toRepresentation.asModule x), hroot_eq x⟩)
  have htrW (g : G) : trace K W (ρW g) = T (of K G g) := by
    have h1 := congrArg (fun p => p.coeff 1) <| hrevPin g (revCharpoly (ρT g))
      (revCharpoly_eval_zero (ρT g)) (by
        have h := hroot_eq (of K G g)
        rwa [revCharpoly_lsmul_of, revCharpoly_lsmul_of, revCharpoly_lsmul_of] at h)
    rw [revCharpoly_coeff_one, revCharpoly_coeff_one] at h1; exact (neg_inj.mp h1).trans (htrT g)
  obtain ⟨eWT⟩ := chebotarev_uniqueness_of_dense_trace hssW hssT dense_univ fun x _ =>
    (htrW x).trans (htrT x).symm
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρW, hssW,
    eWT.toLinearEquiv.finrank_eq.trans hdimT, htrW, fun g => ?_, fun i => ?_,
    fun W' _ _ _ _ _ ρ' hss' htr' => chebotarev_uniqueness_continuousIso_of_dense_trace hss' hssW hS
      fun g hg => (htr' g hg).trans (htrW g).symm⟩
  · rw [show ρW g = eWT.toLinearEquiv.symm.conj (ρT g) from LinearMap.ext fun w =>
      eWT.toLinearEquiv.injective (by
        simp only [conj_apply, comp_apply, LinearEquiv.coe_coe, apply_symm_apply]
        exact LinearMap.congr_fun (eWT.isIntertwining' g) w), LinearEquiv.charpoly_conj, hchT]
  · exact chebotarev_uniqueness_of_dense_trace (ρ₁ := ⟨ρW.toRepresentation.comp (U i).subtype,
        ρW.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)⟩) (ρ₂ := ρH i)
      (isSemisimple_comp_of_normal_le (N := N) (fun g hg => by
        change (QuotientGroup.mk g : G ⧸ N) ∈ H i; rw [(eq_one_iff g).mpr hg]; exact (H i).one_mem)
        hssW) (hssH i) dense_univ fun u _ => (htrW u).trans (hmatch_all i u).symm
/-- **Brauer Induction Base-Change Descent.** -/
theorem brauer_baseChange_descent
    (hbrauer : ∀ γ : G ⧸ N, (1 : K) = ∑ i : ι, (m i : K) * indChar (H i) (ψ i) γ) :
    ∃ (W : Type (max w w' v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (_ : TopologicalSpace W) (_ : IsModuleTopology K W) (ρ : ContinuousRep G K W),
      ρ.toRepresentation.IsSemisimpleRepresentation ∧ Module.finrank K W = n ∧
      (∀ g : G, trace K W (ρ g) = T (of K G g)) ∧
      (∀ g : G, (ρ g).charpoly = pseudotraceCharpoly T (of K G g)) ∧
      (∀ i : ι, Nonempty (Representation.Equiv
        (ρ.toRepresentation.comp ((H i).comap (mk' N)).subtype) (ρH i).toRepresentation)) ∧
      (∀ (W' : Type w₃) [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
        [TopologicalSpace W'] [IsModuleTopology K W'] (ρ' : ContinuousRep G K W'),
        ρ'.toRepresentation.IsSemisimpleRepresentation →
        (∀ g ∈ S, trace K W' (ρ' g) = T (of K G g)) → Nonempty (ρ'.Iso ρ)) :=
  virtual_baseChange_descent hNopen hS T hTcont H ψ m V ρH hssH hmatch le_rfl
    (by simpa using hbrauer)
end VirtualDescent
section ArtinDescent
variable [Finite (G ⧸ N)] (V : ∀ C : Subgroup (G ⧸ N), IsCyclic C → Type w)
  [∀ C hC, AddCommGroup (V C hC)] [∀ C hC, Module K (V C hC)] [∀ C hC, FiniteDimensional K (V C hC)]
  [∀ C hC, TopologicalSpace (V C hC)] [∀ C hC, IsModuleTopology K (V C hC)]
  (ρC : ∀ (C : Subgroup (G ⧸ N)) (hC : IsCyclic C), ContinuousRep (C.comap (mk' N)) K (V C hC))
  (hssC : ∀ (C : Subgroup (G ⧸ N)) (hC : IsCyclic C),
    (ρC C hC).toRepresentation.IsSemisimpleRepresentation)
  (hmatch : ∀ (C : Subgroup (G ⧸ N)) (hC : IsCyclic C) (u : C.comap (mk' N)),
    (u : G) ∈ S → trace K (V C hC) (ρC C hC u) = T (of K G u))
include hssC hmatch
/-- **Artin Solvable Base-Change Descent.** -/
theorem artin_baseChange_descent :
    ∃ (W : Type (max w v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (_ : TopologicalSpace W) (_ : IsModuleTopology K W) (ρ : ContinuousRep G K W),
      ρ.toRepresentation.IsSemisimpleRepresentation ∧ Module.finrank K W = n ∧
      (∀ g : G, trace K W (ρ g) = T (of K G g)) ∧
      (∀ g : G, (ρ g).charpoly = pseudotraceCharpoly T (of K G g)) ∧
      (∀ (C : Subgroup (G ⧸ N)) (hC : IsCyclic C), Nonempty (Representation.Equiv
          (ρ.toRepresentation.comp (C.comap (mk' N)).subtype) (ρC C hC).toRepresentation)) ∧
      (∀ (W' : Type w₃) [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
        [TopologicalSpace W'] [IsModuleTopology K W'] (ρ' : ContinuousRep G K W'),
        ρ'.toRepresentation.IsSemisimpleRepresentation →
        (∀ g ∈ S, trace K W' (ρ' g) = T (of K G g)) → Nonempty (ρ'.Iso ρ)) := by
  classical
  have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  obtain ⟨c, hcSupp, hcEq⟩ := artin_induction_trivial_char (G ⧸ N)
  let ι := {C : Subgroup (G ⧸ N) // IsCyclic C}
  have hdecomp (γ : G ⧸ N) : (Fintype.card (G ⧸ N) : K) =
      ∑ i : ι, (c i.1 : K) * indChar i.1 (1 : i.1 →* Kˣ) γ := by
    have hk := congrArg (Int.cast (R := K)) (hcEq γ)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, indChar_one] at hk ⊢
    rw [hk, ← Finset.sum_subset (Finset.subset_univ _)]
    · symm; exact sum_bij (fun (i : ι) _ => i.1) (fun i _ => mem_filter.mpr ⟨mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun C hC => ⟨⟨C, (mem_filter.mp hC).2⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
    · intro C _ hC; simp [by_contra fun h => hC (mem_filter.mpr ⟨mem_univ _, hcSupp C h⟩)]
  obtain ⟨W, _, _, _, _, _, ρ, hss, hdim, htr, hch, hcomp, huniq⟩ :=
    virtual_baseChange_descent hNopen hS T hTcont (fun i : ι => i.1) (fun _ => 1) (fun i => c i.1)
      (fun i => V i.1 i.2) (fun i => ρC i.1 i.2) (fun i => hssC i.1 i.2) (fun i => hmatch i.1 i.2)
      Fintype.card_pos hdecomp
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ,
    hss, hdim, htr, hch, fun C hC => hcomp ⟨C, hC⟩, huniq⟩
/-- **RACSDC Galois Closure via Artin Solvable Base-Change Descent.** -/
theorem racsdc_galois_closure_of_artin_baseChange (c : G ≃* G) (hc : Continuous c)
    (μ : G →* Kˣ) (hμ : Continuous fun g : G => (μ g : K))
    (hTcsd : ∀ g ∈ S, pseudotraceCharpoly T (of K G (c g)) =
      reciprocalCharpoly (μ g : K) (pseudotraceCharpoly T (of K G g)))
    {z₀ : G} (hc2 : ∀ g : G, c (c g) = z₀ * g * z₀⁻¹) (hcz0 : c z₀ = z₀)
    (hμc : ∀ g : G, μ (c g) = μ g) :
    ∃ (W : Type (max w v)) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (_ : TopologicalSpace W) (_ : IsModuleTopology K W) (ρ : ContinuousRep G K W),
      ρ.toRepresentation.IsSemisimpleRepresentation ∧ Module.finrank K W = n ∧
      (∀ g : G, trace K W (ρ g) = T (of K G g)) ∧
      (∀ (C : Subgroup (G ⧸ N)) (hC : IsCyclic C), Nonempty (Representation.Equiv
          (ρ.toRepresentation.comp (C.comap (mk' N)).subtype) (ρC C hC).toRepresentation)) ∧
      IsConjugateSelfDual c μ ρ.toRepresentation ∧
      (∃ B : LinearMap.BilinForm K W, IsConjugateSelfDualPairing c μ ρ.toRepresentation B) ∧
      (Module.IsSchurSplit K K[G] ρ.toRepresentation.asModule → Odd n →
        (μ z₀ : K) = 1 → LinearMap.det (ρ z₀) = 1 →
        ∃ B : LinearMap.BilinForm K W, IsConjugateSelfDualPairing c μ ρ.toRepresentation B ∧
          ∀ x y : W, B y (ρ z₀ x) = B x y) := by
  obtain ⟨W, _, _, _, _, _, ρ, hss, hdim, htr, hch, hcomp, _⟩ :=
    artin_baseChange_descent.{u, v, w, u} hNopen hS T hTcont V ρC hssC hmatch
  have hcsd := isConjugateSelfDual_of_dense_charpoly ρ hss c hc μ hμ hS fun g hg => by
    rw [hch (c g), hch g, hTcsd g hg]
  obtain ⟨B, hB⟩ := (isConjugateSelfDual_iff_exists_pairing c μ ρ.toRepresentation).mp hcsd
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hss,
    hdim, htr, hcomp, hcsd, ⟨B, hB⟩, fun hsplit hodd hμ1 hdet1 =>
      ⟨B, hB, (bellaicheChenevier_sign_eq_one_of_odd_finrank hsplit hc2 hcz0 hμc hμ1 hdet1
        (hdim.symm ▸ hodd) hB).1⟩⟩
end ArtinDescent
end DescentMain
/-! ### Section 4: Master RACSDC Galois Representation Closure Theorems -/
section CongruenceClosure
variable {O : Type u} {K : Type w} [CommRing O] [Field K] [CharZero K] [IsAlgClosed K]
  [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  (ϖ : O) [IsAdicComplete (Ideal.span {ϖ}) O] (φ : O →+* K)
  (hφ : ∀ U ∈ nhds (0 : K), ∃ m : ℕ, ∀ x ∈ Ideal.span {ϖ ^ m}, φ x ∈ U) {n : ℕ}
include hφ
/-- **Master RACSDC Galois Closure via Congruence Limit.** -/
theorem racsdc_galois_closure_of_congruence_limit {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S : Set G} (hS : Dense S) (P : G → O[X])
    (hP : ∀ g ∈ S, (P g).Monic ∧ (P g).natDegree = n)
    (Tm : ℕ → TaylorRouquierPseudotrace O O[G] n)
    (hcont_mod : ∀ m : ℕ, let _ : TopologicalSpace (O ⧸ Ideal.span {ϖ ^ m}) := ⊥
      Continuous fun g : G => Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (Tm m (of O G g)))
    (hcong : ∀ (m : ℕ) (g : G), g ∈ S → ∀ k ≤ n, symmTrace (Tm m).toLinearMap k (fun _ => of O G g)
      - (-1 : O) ^ k * (k.factorial : O) * (P g).coeff (n - k) ∈ Ideal.span {ϖ ^ m})
    (c : G ≃* G) (hc : Continuous c) (hSc : ∀ g ∈ S, c g ∈ S)
    (μ : G →* Kˣ) (hμ : Continuous fun g : G => (μ g : K))
    (hPcsd : ∀ g ∈ S,
      Polynomial.map φ (P (c g)) = reciprocalCharpoly (μ g : K) (Polynomial.map φ (P g)))
    {z₀ : G} (hc2 : ∀ g : G, c (c g) = z₀ * g * z₀⁻¹) (hcz0 : c z₀ = z₀)
    (hμc : ∀ g : G, μ (c g) = μ g) :
    ∃ (T : TaylorRouquierPseudotrace O O[G] n) (V : Type w) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (_ : TopologicalSpace V) (_ : IsModuleTopology K V)
      (ρ : ContinuousRep G K V),
      Module.finrank K V = n ∧ ρ.toRepresentation.IsSemisimpleRepresentation ∧
      (∀ g : G, trace K V (ρ g) = φ (T (of O G g))) ∧
      (∀ g ∈ S, (ρ g).charpoly = Polynomial.map φ (P g)) ∧
      IsConjugateSelfDual c μ ρ.toRepresentation ∧
      (∃ B : LinearMap.BilinForm K V, IsConjugateSelfDualPairing c μ ρ.toRepresentation B) ∧
      (Module.IsSchurSplit K K[G] ρ.toRepresentation.asModule →
        ∃ B : LinearMap.BilinForm K V, IsConjugateSelfDualPairing c μ ρ.toRepresentation B ∧
          (∀ B', IsConjugateSelfDualPairing c μ ρ.toRepresentation B' →
            ∃! a : Kˣ, B' = (a : K) • B) ∧
          (∃! lam : Kˣ, (lam : K) ^ 2 = (μ z₀ : K) ∧ (lam : K) ^ n = LinearMap.det (ρ z₀) ∧
            (∀ x y : V, B y (ρ z₀ x) = (lam : K) * B x y) ∧
            (∀ x y : V, B y x = (lam : K)⁻¹ * B x (ρ z₀ y))) ∧
          (Odd n → (μ z₀ : K) = 1 → LinearMap.det (ρ z₀) = 1 → ∀ x y : V, B y (ρ z₀ x) = B x y)) ∧
      (∀ (W : Type w₃) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        [TopologicalSpace W] [IsModuleTopology K W] (σ : ContinuousRep G K W),
        σ.toRepresentation.IsSemisimpleRepresentation →
        (∀ g ∈ S, (σ g).charpoly = Polynomial.map φ (P g)) → Nonempty (ρ.Iso σ)) := by
  obtain ⟨T, V, _, _, _, _, _, ρ, _, hdim, hssMod, htr, hch, _⟩ :=
    taylor_congruence_limit_reconstruction.{u, v, w, w} ϖ φ hφ hS P hP Tm hcont_mod hcong
  have hss := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr hssMod
  have hcsd := isConjugateSelfDual_of_dense_charpoly ρ hss c hc μ hμ hS fun g hg => by
    rw [hch (c g) (hSc g hg), hch g hg, hPcsd g hg]
  obtain ⟨B, hB⟩ := (isConjugateSelfDual_iff_exists_pairing c μ ρ.toRepresentation).mp hcsd
  refine ⟨T, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ,
    hdim, hss, htr, hch, hcsd, ⟨B, hB⟩, fun hsplit => ⟨B, hB,
      fun B' hB' => exists_unique_smul_of_isConjugateSelfDualPairing hsplit hB hB',
      hdim ▸ bellaicheChenevier_sign_dichotomy hsplit hc2 hcz0 hμc hB,
      fun hodd hμ1 hdet1 => (bellaicheChenevier_sign_eq_one_of_odd_finrank hsplit hc2 hcz0 hμc
        hμ1 hdet1 (hdim.symm ▸ hodd) hB).1⟩,
    fun W _ _ _ _ _ σ hssσ hchσ => chebotarev_uniqueness_continuousIso_of_dense_trace hss hssσ hS
      fun g hg => by
        have hch_eq := (hch g hg).trans (hchσ g hg).symm
        have hfin : Module.finrank K V = Module.finrank K W := by
          rw [← LinearMap.charpoly_natDegree (ρ g), ← LinearMap.charpoly_natDegree (σ g), hch_eq]
        by_cases hV0 : Module.finrank K V = 0
        · have := Module.finrank_zero_iff.mp hV0; have := Module.finrank_zero_iff.mp (hfin ▸ hV0)
          rw [Subsingleton.elim (ρ g) 0, Subsingleton.elim (σ g) 0, map_zero, map_zero]
        · have : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0, Nat.pos_of_ne_zero hV0⟩⟩
          have : Nonempty (Fin (Module.finrank K W)) := ⟨⟨0, hfin ▸ Nat.pos_of_ne_zero hV0⟩⟩
          rw [LinearMap.trace_eq_matrix_trace K (Module.finBasis K V),
            LinearMap.trace_eq_matrix_trace K (Module.finBasis K W),
            Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
            LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, Fintype.card_fin,
            Fintype.card_fin, hfin, hch_eq]⟩
/-- **RACSDC Galois Closure with Cyclotomic Tate Twist (`μ = ε_ℓ^{1 - n}`).** -/
theorem racsdc_galois_closure_tateTwist (ℓ : ℕ) [Fact ℓ.Prime] {F : Type v} [Field F]
    [Algebra ℤ_[ℓ] K] (hAlgCont : Continuous (algebraMap ℤ_[ℓ] K))
    {S : Set (Field.absoluteGaloisGroup F)} (hS : Dense S)
    (P : Field.absoluteGaloisGroup F → O[X]) (hP : ∀ g ∈ S, (P g).Monic ∧ (P g).natDegree = n)
    (Tm : ℕ → TaylorRouquierPseudotrace O O[Field.absoluteGaloisGroup F] n)
    (hcont_mod : ∀ m : ℕ, let _ : TopologicalSpace (O ⧸ Ideal.span {ϖ ^ m}) := ⊥
      Continuous fun g => Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (Tm m (of O _ g)))
    (hcong : ∀ (m : ℕ) (g : Field.absoluteGaloisGroup F), g ∈ S → ∀ k ≤ n,
      symmTrace (Tm m).toLinearMap k (fun _ => of O _ g) -
        (-1 : O) ^ k * (k.factorial : O) * (P g).coeff (n - k) ∈ Ideal.span {ϖ ^ m})
    (c : Field.absoluteGaloisGroup F ≃* Field.absoluteGaloisGroup F) (hc : Continuous c)
    (hSc : ∀ g ∈ S, c g ∈ S)
    (hPcsd : ∀ g ∈ S, Polynomial.map φ (P (c g)) = reciprocalCharpoly
      (((Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom).comp
        (localCyclotomicCharacter ℓ F ^ (1 - (n : ℤ)))) g : K) (Polynomial.map φ (P g)))
    {z₀ : Field.absoluteGaloisGroup F} (hc2 : ∀ g, c (c g) = z₀ * g * z₀⁻¹) (hcz0 : c z₀ = z₀)
    (hμc : ∀ g, ((Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom).comp
        (localCyclotomicCharacter ℓ F ^ (1 - (n : ℤ)))) (c g) =
      ((Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom).comp
        (localCyclotomicCharacter ℓ F ^ (1 - (n : ℤ)))) g) :
    let ε := (Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom).comp
      (localCyclotomicCharacter ℓ F ^ (1 - (n : ℤ)))
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : TopologicalSpace V) (_ : IsModuleTopology K V)
      (ρ : ContinuousRep (Field.absoluteGaloisGroup F) K V),
      Module.finrank K V = n ∧ ρ.toRepresentation.IsSemisimpleRepresentation ∧
      (∀ g ∈ S, (ρ g).charpoly = Polynomial.map φ (P g)) ∧
      Nonempty ((conjugateRep c ρ.toRepresentation).Equiv (charTwist ε ρ.toRepresentation.dual)) ∧
      (∃ B : LinearMap.BilinForm K V, IsConjugateSelfDualPairing c ε ρ.toRepresentation B) := by
  let ε := (Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom).comp
    (localCyclotomicCharacter ℓ F ^ (1 - (n : ℤ)))
  have hεCont : Continuous fun g : Field.absoluteGaloisGroup F => (ε g : K) := hAlgCont.comp <| by
    have h0 := localCyclotomicCharacter_continuous ℓ F
    change Continuous fun g => ((localCyclotomicCharacter ℓ F g ^ (1 - (n : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    cases (1 - (n : ℤ)) with
    | ofNat k =>
      convert (continuous_pow k).comp (Units.continuous_val.comp h0) using 1; ext g; simp
    | negSucc k =>
      convert (continuous_pow (k + 1)).comp (Units.continuous_coe_inv.comp h0) using 1
      ext g; simp [zpow_negSucc, ← inv_pow]
  obtain ⟨_, V, _, _, _, _, _, ρ, hdim, hss, _, hch, hcsd, hpair, _, _⟩ :=
    racsdc_galois_closure_of_congruence_limit.{u, v, w, w} ϖ φ hφ hS P hP Tm hcont_mod hcong c hc
      hSc ε hεCont hPcsd hc2 hcz0 hμc
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hdim, hss,
    hch, by rwa [isConjugateSelfDual_iff] at hcsd, hpair⟩
end CongruenceClosure
/-- **End-to-End Instantiated RACSDC Closure Witness (`O = ℂ⟦X⟧`, `G = O(3, ℚ)`, `n = 3`).** -/
private theorem racsdc_closure_end_to_end_witness :
    let G := Matrix.orthogonalGroup (Fin 3) ℚ; let _ : TopologicalSpace G := ⊥
    ∃ (c : G ≃* G) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (_ : TopologicalSpace V) (_ : IsModuleTopology ℂ V) (ρ : ContinuousRep G ℂ V)
      (B : LinearMap.BilinForm ℂ V), c ≠ MulEquiv.refl G ∧ (∀ g : G, c (c g) = g) ∧
      Module.finrank ℂ V = 3 ∧ Module.IsSchurSplit ℂ ℂ[G] ρ.toRepresentation.asModule ∧
      IsConjugateSelfDual c 1 ρ.toRepresentation ∧
      IsConjugateSelfDualPairing c 1 ρ.toRepresentation B ∧ (∀ x y : V, B y x = B x y) := by
  intro G _; have : DiscreteTopology G := ⟨rfl⟩; let J : G := diagFlip
  have hJ2 : J * J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J, diagFlip]
  have hJi : J⁻¹ = J := inv_eq_of_mul_eq_one_right hJ2; let c : G ≃* G := MulAut.conj J
  have hc_ne : c ≠ MulEquiv.refl G := fun h => by
    have h1 := congrArg (fun g : G => g.1 0 2) (DFunLike.congr_fun h cycPerm)
    have h2 : (J.1 * cycPerm.1 * J.1) 0 2 = -1 := by
      simp [J, diagFlip, cycPerm, Matrix.mul_apply, Fin.sum_univ_three]
    rw [show (c cycPerm).1 0 2 = -1 by simpa [c, hJi] using h2,
      show (MulEquiv.refl G cycPerm).1 0 2 = 1 by simp [cycPerm]] at h1; norm_num at h1
  have hc2 (g : G) : c (c g) = 1 * g * 1⁻¹ := by
    simp only [c, MulAut.conj_apply, hJi, one_mul, inv_one, mul_one]
    rw [← mul_assoc, ← mul_assoc, hJ2, one_mul, mul_assoc, hJ2, mul_one]
  let O := PowerSeries ℂ; have : IsAdicComplete (⊥ : Ideal ℂ) ℂ :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := 1) (by simp)
  have : IsAdicComplete (Ideal.span {(PowerSeries.X : O)}) O :=
    (show Ideal.span {(PowerSeries.X : O)} = (⊥ : Ideal ℂ).comap PowerSeries.constantCoeff by
      ext f; simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]) ▸
      PowerSeries.isAdicComplete_comap_constantCoeff (⊥ : Ideal ℂ)
  let ιℂ : ℚ →+* ℂ := Rat.castHom ℂ; let ρℂ := orthFinThreeRep ℂ
  let ρℂAlg : ℂ[G] →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ := MonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ _)
    ⟨⟨fun g => g.1.map ιℂ, Matrix.map_one ιℂ (map_zero _) (map_one _)⟩, fun _ _ => Matrix.map_mul⟩
    fun _ _ => Algebra.commutes _ _
  let Tℂ := pseudotraceOfMatrixAlgHom ρℂAlg; let TO := mapMonoidAlgebraPseudotrace PowerSeries.C Tℂ
  let P (g : G) : O[X] := (g.1.map ιℂ).charpoly.map PowerSeries.C
  have hPmap (g : G) : Polynomial.map PowerSeries.constantCoeff (P g) = (ρℂ g).charpoly := by
    simp only [P, Polynomial.map_map, PowerSeries.constantCoeff_comp_C, Polynomial.map_id]
    exact (Matrix.charpoly_toLin' (g.1.map ιℂ)).symm
  have hPcsd (g : G) (_ : g ∈ (Set.univ : Set G)) :
      Polynomial.map PowerSeries.constantCoeff (P (c g)) =
        reciprocalCharpoly ((1 : G →* ℂˣ) g : ℂ) (Polynomial.map PowerSeries.constantCoeff (P g))
          := by
    rw [hPmap (c g), hPmap g, ← charpoly_charTwist_dual 1 ρℂ g, Representation.charTwist_one,
      Representation.dual_apply, show (Module.Dual.transpose (ρℂ g⁻¹)).charpoly = (ρℂ g⁻¹).charpoly
        from charpoly_dualMap _, show ρℂ (c g) = Matrix.toLin' ((c g).1.map ιℂ) from rfl,
      show ρℂ g⁻¹ = Matrix.toLin' (g⁻¹.1.map ιℂ) from rfl, Matrix.charpoly_toLin',
      Matrix.charpoly_toLin', show (c g).1.map ιℂ = J.1.map ιℂ * g.1.map ιℂ * J.1.map ιℂ by
        simp [c, hJi, Matrix.map_mul], Matrix.charpoly_mul_comm, ← mul_assoc,
      show J.1.map ιℂ * J.1.map ιℂ = 1 by rw [← Matrix.map_mul, ← Submonoid.coe_mul, hJ2]; simp,
      one_mul, show g⁻¹.1 = g.1ᵀ by
        rw [← mul_one g⁻¹.1, ← (Matrix.mem_orthogonalGroup_iff (Fin 3) ℚ).mp g.2, ← mul_assoc,
          ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul],
      Matrix.transpose_map, Matrix.charpoly_transpose]
  have hcong (m : ℕ) (g : G) (_ : g ∈ (Set.univ : Set G)) (k : ℕ) (hk : k ≤ 3) :
      symmTrace TO.toLinearMap k (fun _ => of O G g) - (-1 : O) ^ k * (k.factorial : O) *
        (P g).coeff (3 - k) ∈ Ideal.span {(PowerSeries.X : O) ^ m} := by
    have hc := pseudotraceCharpoly_coeff Tℂ (of ℂ G g) hk
    rw [pseudotraceCharpoly_ofMatrixAlgHom, show ρℂAlg (of ℂ G g) = g.1.map ιℂ by
      simp [ρℂAlg, MonoidAlgebra.of_apply, MonoidAlgebra.liftNCAlgHom]] at hc
    have hℂ0 : symmTrace Tℂ.toLinearMap k (fun _ => of ℂ G g) =
        (-1 : ℂ) ^ k * (k.factorial : ℂ) * (g.1.map ιℂ).charpoly.coeff (3 - k) := by
      have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hc]; field_simp [hf]
      linear_combination (symmTrace Tℂ.toLinearMap k fun _ => of ℂ G g) *
        (show ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 by rw [← mul_pow]; simp).symm
    rw [show symmTrace TO.toLinearMap k (fun _ => of O G g) -
        (-1 : O) ^ k * (k.factorial : O) * (P g).coeff (3 - k) = 0 by
      rw [show TO = mapMonoidAlgebraPseudotrace PowerSeries.C Tℂ from rfl,
        symmTrace_mapMonoidAlgebraPseudotrace_of PowerSeries.C Tℂ k (fun _ => g), hℂ0,
        Polynomial.coeff_map]; simp]; exact (Ideal.span _).zero_mem
  obtain ⟨_, V, _, _, _, _, _, ρ, hdim, _, _, _, hcsd, _, hschur, huniq⟩ :=
    racsdc_galois_closure_of_congruence_limit (PowerSeries.X : O) PowerSeries.constantCoeff
      (fun U hU => ⟨1, fun x hx => (PowerSeries.X_dvd_iff.mp <| Ideal.mem_span_singleton.mp <|
        pow_one (PowerSeries.X : O) ▸ hx) ▸ mem_of_mem_nhds hU⟩)
      dense_univ P (fun g _ => ⟨(Matrix.charpoly_monic _).map _, by
        rw [Polynomial.natDegree_map_eq_of_injective PowerSeries.C_injective]
        simp [Matrix.charpoly_natDegree_eq_dim]⟩)
      (fun _ => TO) (fun _ => by intro _; exact continuous_of_discreteTopology)
      hcong c continuous_of_discreteTopology (fun _ _ => Set.mem_univ _) 1 continuous_const hPcsd
      hc2 (by simp) (fun _ => rfl)
  have hsplitℂ := orthFinThreeRep_isSchurSplit ℂ
  obtain ⟨eIso⟩ := huniq (Fin 3 → ℂ) ⟨ρℂ, continuous_prod_of_discrete_left.mpr fun g =>
      IsModuleTopology.continuous_of_linearMap (ρℂ g)⟩
    ((isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr <|
      have := hsplitℂ.isSimpleModule; inferInstance) fun g _ => (hPmap g).symm
  have hsplitρ := isSchurSplit_of_equiv eIso.toRepresentationEquiv hsplitℂ
  obtain ⟨B, hB, _, _, hsign⟩ := hschur hsplitρ
  exact ⟨c, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ, B,
    hc_ne, fun g => by simpa using hc2 g, hdim, hsplitρ, hcsd, hB, fun x y => by
      simpa [map_one] using hsign ⟨1, rfl⟩ rfl (by simp [map_one]) x y⟩
end PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
