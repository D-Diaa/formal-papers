module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.AffineLciLift

/-!
# Artinian Square-Zero Torsor Theory and First-Order Lifts

This module develops the axiomatic square-zero extension torsor (`ArtinRingStep`, `torsorAct`,
`existsUnique_torsorAct`), localization and ring-equivalence compatibility (`away`,
`torsorAct_map_away`, `torsorAct_map_equiv`), and first-order normal-bundle lifts
(`trivialFirstOrderLift`, `firstOrderLift`) used to glue affine LCI deformations on overlaps.
-/

@[expose] public section

noncomputable section


namespace TauCeti.AlgebraicGeometry

universe u

section AffineDeformation

variable {k : Type u} [Field k] {r : ℕ}

/-- Axiomatic square-zero extension step `Q_{n+1} → Q_n` with top-degree kernel `Q_0` (applying
uniformly to `PolyArtin k r (n + 1)` AND its localizations `Localization.Away s`!). -/
structure ArtinRingStep where
  /-- Base ring $Q_0$. -/
  Q₀ : Type u
  /-- Previous Artinian level $Q_n$. -/
  Qₙ : Type u
  /-- Next Artinian level $Q_{n+1}$. -/
  Q₁ : Type u
  [ring₀ : CommRing Q₀]
  [ringₙ : CommRing Qₙ]
  [ring₁ : CommRing Q₁]
  /-- Projection $Q_{n+1} \to Q_n$. -/
  proj : Q₁ →+* Qₙ
  /-- Augmentation $Q_{n+1} \to Q_0$. -/
  toBase : Q₁ →+* Q₀
  /-- Top-degree embedding $Q_0 \hookrightarrow Q_{n+1}$ onto $\ker(\mathrm{proj})$. -/
  mulTop : Q₀ →+ Q₁
  /-- Uniformizer element $t \in Q_{n+1}$ generating $\ker(\mathrm{toBase})$. -/
  t : Q₁
  proj_surj : Function.Surjective proj
  toBase_surj : Function.Surjective toBase
  mulTop_inj : Function.Injective mulTop
  proj_eq_zero_iff : ∀ g : Q₁, proj g = 0 ↔ ∃ f : Q₀, g = mulTop f
  mul_mulTop : ∀ (a : Q₁) (f : Q₀), a * mulTop f = mulTop (toBase a * f)
  toBase_mulTop : ∀ f : Q₀, toBase (mulTop f) = 0
  toBase_t : toBase t = 0
  toBase_eq_zero_iff : ∀ g : Q₁, toBase g = 0 ↔ ∃ h : Q₁, g = t * h

attribute [instance] ArtinRingStep.ring₀ ArtinRingStep.ringₙ ArtinRingStep.ring₁

/-- Flat lift predicate in an arbitrary `ArtinRingStep`. -/
structure ArtinRingStep.IsFlatLift (S : ArtinRingStep.{u}) (I₀ : Ideal S.Q₀)
    (Iₙ : Ideal S.Qₙ) (I₁ : Ideal S.Q₁) : Prop where
  map_proj : I₁.map S.proj = Iₙ
  map_toBase : I₁.map S.toBase = I₀
  mulTop_mem_iff : ∀ f : S.Q₀, S.mulTop f ∈ I₁ ↔ f ∈ I₀
  t_mul_mem : ∀ g : S.Q₁, S.t * g ∈ I₁ → S.proj g ∈ Iₙ

/-- The torsor action of `ξ : I₀.Cotangent →ₗ[Q₀ ⧸ I₀] Q₀ ⧸ I₀` on a flat lift `I₁ ◁ S.Q₁`. -/
def ArtinRingStep.torsorAct (S : ArtinRingStep.{u}) (I₀ : Ideal S.Q₀)
    (ξ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀) (I₁ : Ideal S.Q₁) : Ideal S.Q₁ where
  carrier := {g | ∃ f ∈ I₁, ∃ hf0 : S.toBase f ∈ I₀, ∃ h : S.Q₀,
    g = f + S.mulTop h ∧
    Ideal.Quotient.mk I₀ h = -ξ (I₀.toCotangent ⟨S.toBase f, hf0⟩)}
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, hf₁0, h₁, rfl, hh₁⟩ ⟨f₂, hf₂, hf₂0, h₂, rfl, hh₂⟩
    refine ⟨f₁ + f₂, add_mem hf₁ hf₂, by rw [map_add]; exact add_mem hf₁0 hf₂0, h₁ + h₂, ?_, ?_⟩
    · rw [map_add]; ring
    · have hsum : (⟨S.toBase (f₁ + f₂), by rw [map_add]; exact add_mem hf₁0 hf₂0⟩ : I₀) =
          ⟨S.toBase f₁, hf₁0⟩ + ⟨S.toBase f₂, hf₂0⟩ := by ext; simp [map_add]
      rw [map_add, hh₁, hh₂, hsum, map_add, map_add, neg_add]
  zero_mem' := by
    refine ⟨0, zero_mem I₁, by rw [map_zero]; exact zero_mem I₀, 0, by simp, ?_⟩
    have h0 : (⟨S.toBase 0, by rw [map_zero]; exact zero_mem I₀⟩ : I₀) = 0 := by ext; simp
    rw [h0, map_zero, map_zero, map_zero, neg_zero]
  smul_mem' := by
    rintro a g ⟨f, hf, hf0, h, rfl, hh⟩
    refine ⟨a * f, Ideal.mul_mem_left I₁ a hf,
      by rw [map_mul]; exact Ideal.mul_mem_left I₀ _ hf0, S.toBase a * h, ?_, ?_⟩
    · simp only [smul_eq_mul, mul_add, S.mul_mulTop]
    · have hmul : (⟨S.toBase (a * f), by rw [map_mul]; exact Ideal.mul_mem_left I₀ _ hf0⟩ : I₀) =
          S.toBase a • (⟨S.toBase f, hf0⟩ : I₀) := by ext; simp [map_mul, smul_eq_mul]
      rw [map_mul, hh, hmul, map_smul]
      change Ideal.Quotient.mk I₀ (S.toBase a) * -ξ (I₀.toCotangent ⟨S.toBase f, hf0⟩) =
        -ξ ((Ideal.Quotient.mk I₀ (S.toBase a)) • I₀.toCotangent ⟨S.toBase f, hf0⟩)
      rw [map_smul, smul_eq_mul]
      ring

lemma ArtinRingStep.torsorAct_isFlatLift (S : ArtinRingStep.{u}) {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁)
    (ξ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀) :
    S.IsFlatLift I₀ Iₙ (S.torsorAct I₀ ξ I₁) where
  map_proj := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective _ S.proj_surj, ← hflat.map_proj,
      Ideal.mem_map_iff_of_surjective _ S.proj_surj]
    constructor
    · rintro ⟨_, ⟨f, hf, _, h, rfl, _⟩, rfl⟩
      refine ⟨f, hf, ?_⟩
      have h0 : S.proj (S.mulTop h) = 0 := (S.proj_eq_zero_iff _).mpr ⟨h, rfl⟩
      rw [map_add, h0, add_zero]
    · rintro ⟨f, hf, rfl⟩
      have hf0 : S.toBase f ∈ I₀ := hflat.map_toBase ▸ Ideal.mem_map_of_mem _ hf
      obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (-ξ (I₀.toCotangent ⟨S.toBase f, hf0⟩))
      refine ⟨f + S.mulTop h, ⟨f, hf, hf0, h, rfl, hh⟩, ?_⟩
      have h0 : S.proj (S.mulTop h) = 0 := (S.proj_eq_zero_iff _).mpr ⟨h, rfl⟩
      rw [map_add, h0, add_zero]
  map_toBase := by
    ext y
    have hmem_base : y ∈ I₀ ↔ y ∈ I₁.map S.toBase := by rw [hflat.map_toBase]
    rw [Ideal.mem_map_iff_of_surjective _ S.toBase_surj, hmem_base,
      Ideal.mem_map_iff_of_surjective _ S.toBase_surj]
    constructor
    · rintro ⟨_, ⟨f, hf, _, h, rfl, _⟩, rfl⟩
      exact ⟨f, hf, by rw [map_add, S.toBase_mulTop, add_zero]⟩
    · rintro ⟨f, hf, rfl⟩
      have hf0 : S.toBase f ∈ I₀ := hflat.map_toBase ▸ Ideal.mem_map_of_mem _ hf
      obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (-ξ (I₀.toCotangent ⟨S.toBase f, hf0⟩))
      exact ⟨f + S.mulTop h, ⟨f, hf, hf0, h, rfl, hh⟩, by rw [map_add, S.toBase_mulTop, add_zero]⟩
  mulTop_mem_iff := fun u => by
    constructor
    · rintro ⟨f, hf, hf0, h, heq, hh⟩
      have hf_proj : S.proj f = 0 := by
        have h1 : S.proj (S.mulTop u) = S.proj (f + S.mulTop h) := congrArg S.proj heq
        rw [(S.proj_eq_zero_iff _).mpr ⟨u, rfl⟩, map_add,
          (S.proj_eq_zero_iff _).mpr ⟨h, rfl⟩, add_zero] at h1
        exact h1.symm
      obtain ⟨v, rfl⟩ := (S.proj_eq_zero_iff f).mp hf_proj
      have hv0 : v ∈ I₀ := (hflat.mulTop_mem_iff v).mp hf
      have hsub : (⟨S.toBase (S.mulTop v), hf0⟩ : I₀) = 0 := by
        ext; exact S.toBase_mulTop v
      rw [hsub, map_zero, map_zero, neg_zero, Ideal.Quotient.eq_zero_iff_mem] at hh
      have hu_eq : u = v + h := S.mulTop_inj (by rw [map_add]; exact heq)
      rw [hu_eq]
      exact add_mem hv0 hh
    · intro hu
      refine ⟨S.mulTop u, (hflat.mulTop_mem_iff u).mpr hu,
        by rw [S.toBase_mulTop]; exact zero_mem I₀, 0, by simp, ?_⟩
      have h0 : (⟨S.toBase (S.mulTop u), by rw [S.toBase_mulTop]; exact zero_mem I₀⟩ : I₀) = 0 := by
        ext; exact S.toBase_mulTop u
      rw [h0, map_zero, map_zero, map_zero, neg_zero]
  t_mul_mem := fun g hg => by
    obtain ⟨f, hf, hf0, h, heq, hh⟩ := hg
    have hf_base : S.toBase f = 0 := by
      have h1 := congrArg S.toBase heq
      rw [map_mul, S.toBase_t, zero_mul, map_add, S.toBase_mulTop, add_zero] at h1
      exact h1.symm
    have hsub : (⟨S.toBase f, hf0⟩ : I₀) = 0 := by ext; exact hf_base
    rw [hsub, map_zero, map_zero, neg_zero, Ideal.Quotient.eq_zero_iff_mem] at hh
    have htg : S.t * g ∈ I₁ := by
      rw [heq]
      exact add_mem hf ((hflat.mulTop_mem_iff h).mpr hh)
    exact hflat.t_mul_mem g htg

lemma ArtinRingStep.torsorAct_zero (S : ArtinRingStep.{u}) {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) :
    S.torsorAct I₀ 0 I₁ = I₁ := by
  ext g
  constructor
  · rintro ⟨f, hf, _, h, rfl, hh⟩
    simp only [LinearMap.zero_apply, neg_zero, Ideal.Quotient.eq_zero_iff_mem] at hh
    exact add_mem hf ((hflat.mulTop_mem_iff h).mpr hh)
  · intro hg
    have hg0 : S.toBase g ∈ I₀ := hflat.map_toBase ▸ Ideal.mem_map_of_mem _ hg
    exact ⟨g, hg, hg0, 0, by simp, by simp⟩

lemma ArtinRingStep.torsorAct_add (S : ArtinRingStep.{u}) {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁} (_hflat : S.IsFlatLift I₀ Iₙ I₁)
    (ξ₁ ξ₂ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀) :
    S.torsorAct I₀ (ξ₁ + ξ₂) I₁ = S.torsorAct I₀ ξ₁ (S.torsorAct I₀ ξ₂ I₁) := by
  ext g
  constructor
  · rintro ⟨f, hf, hf0, h, rfl, hh⟩
    obtain ⟨h₂, hh₂⟩ := Ideal.Quotient.mk_surjective (-ξ₂ (I₀.toCotangent ⟨S.toBase f, hf0⟩))
    have hf2_mem : f + S.mulTop h₂ ∈ S.torsorAct I₀ ξ₂ I₁ := ⟨f, hf, hf0, h₂, rfl, hh₂⟩
    have hf2_base : S.toBase (f + S.mulTop h₂) = S.toBase f := by
      rw [map_add, S.toBase_mulTop, add_zero]
    refine ⟨f + S.mulTop h₂, hf2_mem, hf2_base ▸ hf0, h - h₂, ?_, ?_⟩
    · rw [map_sub]; ring
    · have hcot : (⟨S.toBase (f + S.mulTop h₂), hf2_base ▸ hf0⟩ : I₀) = ⟨S.toBase f, hf0⟩ := by
        ext; exact hf2_base
      rw [map_sub, hh, hh₂, hcot, LinearMap.add_apply]
      ring
  · rintro ⟨_, ⟨f, hf, hf0, h₂, rfl, hh₂⟩, hf20, h₁, rfl, hh₁⟩
    have hf2_base : S.toBase (f + S.mulTop h₂) = S.toBase f := by
      rw [map_add, S.toBase_mulTop, add_zero]
    have hcot : (⟨S.toBase (f + S.mulTop h₂), hf20⟩ : I₀) = ⟨S.toBase f, hf0⟩ := by
      ext; exact hf2_base
    refine ⟨f, hf, hf0, h₂ + h₁, ?_, ?_⟩
    · rw [map_add]; ring
    · rw [map_add, hh₂, hh₁, hcot, LinearMap.add_apply]
      ring

/-- Any two flat lifts `I₁, I₁'` of the same `Iₙ` share the exact same intersection with
`ker S.toBase`. -/
lemma ArtinRingStep.mem_of_toBase_eq_zero (S : ArtinRingStep.{u}) {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ I₁' : Ideal S.Q₁}
    (h1 : S.IsFlatLift I₀ Iₙ I₁) (h2 : S.IsFlatLift I₀ Iₙ I₁')
    {d : S.Q₁} (hd1 : d ∈ I₁) (hd0 : S.toBase d = 0) : d ∈ I₁' := by
  obtain ⟨g, rfl⟩ := (S.toBase_eq_zero_iff d).mp hd0
  have hgn : S.proj g ∈ Iₙ := h1.t_mul_mem g hd1
  rw [← h2.map_proj, Ideal.mem_map_iff_of_surjective _ S.proj_surj] at hgn
  obtain ⟨g', hg', hg'p⟩ := hgn
  have hdiff : S.proj (g - g') = 0 := by rw [map_sub, hg'p, sub_self]
  obtain ⟨v, hv⟩ := (S.proj_eq_zero_iff _).mp hdiff
  have hkill : S.t * (g - g') = 0 := by
    rw [hv, S.mul_mulTop, S.toBase_t, zero_mul, map_zero]
  have heq : S.t * g = S.t * g' := sub_eq_zero.mp (by rw [← mul_sub, hkill])
  rw [heq]
  exact Ideal.mul_mem_left I₁' S.t hg'

/-- **Free and transitive torsor theorem**: any two flat lifts `I₁, I₁'` of the same `Iₙ` differ by
a unique normal-bundle element `ξ : I₀.Cotangent →ₗ[Q₀ ⧸ I₀] Q₀ ⧸ I₀`. -/
theorem ArtinRingStep.existsUnique_torsorAct (S : ArtinRingStep.{u}) {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ I₁' : Ideal S.Q₁}
    (h1 : S.IsFlatLift I₀ Iₙ I₁) (h2 : S.IsFlatLift I₀ Iₙ I₁') :
    ∃! ξ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀, S.torsorAct I₀ ξ I₁ = I₁' := by
  classical
  have hdiff_exists : ∀ a : I₀, ∃ (f : S.Q₁) (f' : S.Q₁) (h : S.Q₀),
      f ∈ I₁ ∧ f' ∈ I₁' ∧ S.toBase f = a.1 ∧ f' = f + S.mulTop h := fun a => by
    have ha1 : a.1 ∈ I₁.map S.toBase := h1.map_toBase.symm ▸ a.2
    obtain ⟨f, hf, hfb⟩ := (Ideal.mem_map_iff_of_surjective _ S.toBase_surj).mp ha1
    have hfp : S.proj f ∈ I₁'.map S.proj := by
      rw [h2.map_proj, ← h1.map_proj]
      exact Ideal.mem_map_of_mem _ hf
    obtain ⟨f', hf', hfp'⟩ := (Ideal.mem_map_iff_of_surjective _ S.proj_surj).mp hfp
    have h0 : S.proj (f' - f) = 0 := by rw [map_sub, hfp', sub_self]
    obtain ⟨h, hh⟩ := (S.proj_eq_zero_iff _).mp h0
    exact ⟨f, f', h, hf, hf', hfb, eq_add_of_sub_eq' hh⟩
  have hdiff_uniq : ∀ (a : I₀) (f₁ f₁' f₂ f₂' : S.Q₁) (h₁ h₂ : S.Q₀),
      f₁ ∈ I₁ → f₁' ∈ I₁' → S.toBase f₁ = a.1 → f₁' = f₁ + S.mulTop h₁ →
      f₂ ∈ I₁ → f₂' ∈ I₁' → S.toBase f₂ = a.1 → f₂' = f₂ + S.mulTop h₂ →
      Ideal.Quotient.mk I₀ h₁ = Ideal.Quotient.mk I₀ h₂ := by
    intro a f₁ f₁' f₂ f₂' h₁ h₂ hf₁ hf₁' hb₁ he₁ hf₂ hf₂' hb₂ he₂
    have hd_mem : f₁ - f₂ ∈ I₁' :=
      S.mem_of_toBase_eq_zero h1 h2 (sub_mem hf₁ hf₂) (by rw [map_sub, hb₁, hb₂, sub_self])
    have htop_mem : S.mulTop (h₁ - h₂) ∈ I₁' := by
      have heq : S.mulTop (h₁ - h₂) = (f₁' - f₂') - (f₁ - f₂) := by
        rw [map_sub, he₁, he₂]; ring
      rw [heq]
      exact sub_mem (sub_mem hf₁' hf₂') hd_mem
    rw [Ideal.Quotient.eq]
    exact (h2.mulTop_mem_iff (h₁ - h₂)).mp htop_mem
  let ηFun : I₀ → S.Q₀ ⧸ I₀ := fun a =>
    -Ideal.Quotient.mk I₀ (hdiff_exists a).choose_spec.choose_spec.choose
  have hη_eq : ∀ (a : I₀) (f f' : S.Q₁) (h : S.Q₀),
      f ∈ I₁ → f' ∈ I₁' → S.toBase f = a.1 → f' = f + S.mulTop h →
      ηFun a = -Ideal.Quotient.mk I₀ h := fun a f f' h hf hf' hb he => by
    let f₀ := (hdiff_exists a).choose
    let f₀' := (hdiff_exists a).choose_spec.choose
    let h₀ := (hdiff_exists a).choose_spec.choose_spec.choose
    obtain ⟨hf₀, hf₀', hb₀, he₀⟩ := (hdiff_exists a).choose_spec.choose_spec.choose_spec
    dsimp only [ηFun]
    congr 1
    exact hdiff_uniq a f₀ f₀' f f' h₀ h hf₀ hf₀' hb₀ he₀ hf hf' hb he
  let η : I₀ →ₗ[S.Q₀] (S.Q₀ ⧸ I₀) :=
    { toFun := ηFun
      map_add' := fun a b => by
        obtain ⟨fa, fa', ha, hfa, hfa', hba, hea⟩ := hdiff_exists a
        obtain ⟨fb, fb', hb, hfb, hfb', hbb, heb⟩ := hdiff_exists b
        have hsum := hη_eq (a + b) (fa + fb) (fa' + fb') (ha + hb)
          (add_mem hfa hfb) (add_mem hfa' hfb') (by simp [map_add, hba, hbb])
          (by rw [hea, heb, map_add]; ring)
        rw [hsum, map_add, neg_add, hη_eq a fa fa' ha hfa hfa' hba hea,
          hη_eq b fb fb' hb hfb hfb' hbb heb]
      map_smul' := fun r a => by
        obtain ⟨fa, fa', ha, hfa, hfa', hba, hea⟩ := hdiff_exists a
        obtain ⟨rL, hrL⟩ := S.toBase_surj r
        have hmul := hη_eq (r • a) (rL * fa) (rL * fa') (r * ha)
          (Ideal.mul_mem_left I₁ rL hfa) (Ideal.mul_mem_left I₁' rL hfa')
          (by simp [map_mul, hrL, hba, smul_eq_mul])
          (by rw [hea, mul_add, S.mul_mulTop, hrL])
        rw [hmul, map_mul, hη_eq a fa fa' ha hfa hfa' hba hea]
        change -((Ideal.Quotient.mk I₀ r) * Ideal.Quotient.mk I₀ ha) =
          (Ideal.Quotient.mk I₀ r) * (-Ideal.Quotient.mk I₀ ha)
        ring }
  have hη_vanish : (I₀ • ⊤ : Submodule S.Q₀ I₀) ≤ LinearMap.ker η := by
    rw [Submodule.smul_le]
    intro r hr a _
    rw [LinearMap.mem_ker, map_smul]
    change Ideal.Quotient.mk I₀ r * η a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  let ξ_Q0 : I₀.Cotangent →ₗ[S.Q₀] (S.Q₀ ⧸ I₀) :=
    Submodule.liftQ (I₀ • ⊤) η hη_vanish
  let ξ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] (S.Q₀ ⧸ I₀) :=
    { toFun := ξ_Q0
      map_add' := ξ_Q0.map_add'
      map_smul' := fun b x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact ξ_Q0.map_smul' r x }
  have hξ_toCotangent : ∀ a : I₀, ξ (I₀.toCotangent a) = η a := fun _ => rfl
  refine ⟨ξ, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨f, hf, hf0, h, rfl, hh⟩
      obtain ⟨f₀, f₀', h₀, hf₀, hf₀', hb₀, he₀⟩ := hdiff_exists ⟨S.toBase f, hf0⟩
      have hh_eq : Ideal.Quotient.mk I₀ h = Ideal.Quotient.mk I₀ h₀ := by
        rw [hh, hξ_toCotangent]
        change -ηFun ⟨S.toBase f, hf0⟩ = Ideal.Quotient.mk I₀ h₀
        rw [hη_eq ⟨S.toBase f, hf0⟩ f₀ f₀' h₀ hf₀ hf₀' hb₀ he₀, neg_neg]
      have hd_mem : f - f₀ ∈ I₁' :=
        S.mem_of_toBase_eq_zero h1 h2 (sub_mem hf hf₀) (by rw [map_sub, hb₀, sub_self])
      have htop_mem : S.mulTop (h - h₀) ∈ I₁' :=
        (h2.mulTop_mem_iff (h - h₀)).mpr (Ideal.Quotient.eq.mp hh_eq)
      have hdecomp : f + S.mulTop h = f₀' + (f - f₀) + S.mulTop (h - h₀) := by
        rw [he₀, map_sub]; ring
      rw [hdecomp]
      exact add_mem (add_mem hf₀' hd_mem) htop_mem
    · intro hg
      have hgp : S.proj g ∈ I₁.map S.proj := by
        rw [h1.map_proj, ← h2.map_proj]
        exact Ideal.mem_map_of_mem _ hg
      obtain ⟨f, hf, hfp⟩ := (Ideal.mem_map_iff_of_surjective _ S.proj_surj).mp hgp
      have h0 : S.proj (g - f) = 0 := by rw [map_sub, hfp, sub_self]
      obtain ⟨h, hh⟩ := (S.proj_eq_zero_iff _).mp h0
      have hf0 : S.toBase f ∈ I₀ := h1.map_toBase ▸ Ideal.mem_map_of_mem _ hf
      have hge : g = f + S.mulTop h := eq_add_of_sub_eq' hh
      refine ⟨f, hf, hf0, h, hge, ?_⟩
      rw [hξ_toCotangent]
      change Ideal.Quotient.mk I₀ h = -ηFun ⟨S.toBase f, hf0⟩
      rw [hη_eq ⟨S.toBase f, hf0⟩ f g h hf hg rfl hge, neg_neg]
  · intro ξ' hξ'
    ext x
    obtain ⟨a, rfl⟩ := I₀.toCotangent_surjective x
    obtain ⟨f, f', h, hf, hf', hb, he⟩ := hdiff_exists a
    have hf'_mem : f' ∈ S.torsorAct I₀ ξ' I₁ := hξ'.symm ▸ hf'
    obtain ⟨f₁, hf₁, hf₁0, h₁, he₁, hh₁⟩ := hf'_mem
    have hbase_eq : S.toBase f₁ = a.1 := by
      have h1' := congrArg S.toBase he
      have h2' := congrArg S.toBase he₁
      rw [map_add, S.toBase_mulTop, add_zero, hb] at h1'
      rw [map_add, S.toBase_mulTop, add_zero] at h2'
      exact h2'.symm.trans h1'
    have hdiff_I1 : f₁ - f ∈ I₁ := sub_mem hf₁ hf
    have hdiff_I1' : f₁ - f ∈ I₁' :=
      S.mem_of_toBase_eq_zero h1 h2 hdiff_I1 (by rw [map_sub, hbase_eq, hb, sub_self])
    have htop_mem : S.mulTop (h₁ - h) ∈ I₁' := by
      have heq : S.mulTop (h₁ - h) = -(f₁ - f) := by
        have : f₁ + S.mulTop h₁ = f + S.mulTop h := he₁.symm.trans he
        rw [map_sub]; linear_combination this
      rw [heq]
      exact neg_mem hdiff_I1'
    have hmk_eq : Ideal.Quotient.mk I₀ h₁ = Ideal.Quotient.mk I₀ h :=
      Ideal.Quotient.eq.mpr ((h2.mulTop_mem_iff _).mp htop_mem)
    have hsub : (⟨S.toBase f₁, hf₁0⟩ : I₀) = a := Subtype.ext hbase_eq
    rw [hξ_toCotangent]
    change ξ' (I₀.toCotangent a) = ηFun a
    rw [hη_eq a f f' h hf hf' hb he]
    rw [hsub] at hh₁
    rw [← neg_neg (ξ' (I₀.toCotangent a)), ← hh₁, hmk_eq]

variable (k) in
/-- The polynomial `ArtinRingStep` at level `n → n + 1`. -/
abbrev polyArtinStep (r n : ℕ) : ArtinRingStep.{u} where
  Q₀ := MvPolynomial (Fin r) k
  Qₙ := PolyArtin k r n
  Q₁ := PolyArtin k r (n + 1)
  proj := (polyArtinProj k r n).toRingHom
  toBase := (polyToBase k r (n + 1)).toRingHom
  mulTop := (polyMulTop k r n).toAddMonoidHom
  t := MvPolynomial.C (artinT k (n + 1))
  proj_surj := polyArtinProj_surjective k r n
  toBase_surj := polyToBase_surjective k r (n + 1)
  mulTop_inj := polyMulTop_injective k r n
  proj_eq_zero_iff := polyArtinProj_eq_zero_iff k r n
  mul_mulTop := polyMulTop_mul_left k r n
  toBase_mulTop := fun f => by
    change polyToBase k r (n + 1) (polyMulTop k r n f) = 0
    rw [← polyToBase_polyArtinProj k r n, polyArtinProj_polyMulTop, map_zero]
  toBase_t := by
    change polyToBase k r (n + 1) (MvPolynomial.C (artinT k (n + 1))) = 0
    rw [polyToBase_C, artinToField_artinT, map_zero]
  toBase_eq_zero_iff := polyToBase_eq_zero_iff k r (n + 1)

/-- Every `FlatLiftChain` automatically satisfies the `t_mul_mem` condition at its top step. -/
lemma FlatLiftChain.t_mul_mem {I_base : Ideal (MvPolynomial (Fin r) k)} :
    ∀ {n : ℕ} (C : FlatLiftChain I_base (n + 1)) (g : PolyArtin k r (n + 1)),
      MvPolynomial.C (artinT k (n + 1)) * g ∈ C.ideal (Fin.last (n + 1)) →
      polyArtinProj k r n g ∈ C.ideal (Fin.last n).castSucc
  | 0, C, g, hg => by
    have hstep := C.step_last
    have hmul : MvPolynomial.C (artinT k 1) * g = polyMulTop k r 0 (polyToBase k r 1 g) := by
      have h1 := polyMulTop_mul_left k r 0 g 1
      rw [polyMulTop_def, map_one, mul_one, mul_one] at h1
      change g * MvPolynomial.C (artinT k 1 ^ 1) = _ at h1
      rw [pow_one] at h1
      rw [mul_comm, h1]
    have hbase : polyToBase k r 1 g ∈ I_base := by
      rw [← hstep.mulTop_mem_iff, ← hmul]
      exact hg
    have hproj_mem : polyArtinZeroEquiv k r (polyArtinProj k r 0 g) ∈
        (C.ideal 0).map (polyArtinZeroEquiv k r).toRingEquiv.toRingHom := by
      rw [C.base_eq, polyArtinZeroEquiv_apply, polyToBase_polyArtinProj]
      exact hbase
    rw [Ideal.mem_map_iff_of_surjective (polyArtinZeroEquiv k r).toRingEquiv.toRingHom
      (polyArtinZeroEquiv k r).surjective] at hproj_mem
    obtain ⟨y, hy, hy_eq⟩ := hproj_mem
    have hgy : polyArtinProj k r 0 g = y := (polyArtinZeroEquiv k r).injective hy_eq.symm
    simpa [hgy] using hy
  | n + 1, C, g, hg => by
    let C' : FlatLiftChain I_base (n + 1) :=
      { ideal := fun a => C.ideal a.castSucc
        base_eq := C.base_eq
        step := fun a => C.step a.castSucc }
    have hstep := C.step_last
    have hstep_prev := C'.step_last
    have hproj_t : MvPolynomial.C (artinT k (n + 1)) * polyArtinProj k r (n + 1) g ∈
        C'.ideal (Fin.last (n + 1)) := by
      have h1 : polyArtinProj k r (n + 1) (MvPolynomial.C (artinT k (n + 2)) * g) ∈
          (C.ideal (Fin.last (n + 2))).map (polyArtinProj k r (n + 1)).toRingHom :=
        Ideal.mem_map_of_mem _ hg
      rw [hstep.map_proj] at h1
      rw [map_mul, polyArtinProj_C, artinProj_artinT] at h1
      exact h1
    have hprev_mem : polyArtinProj k r n (polyArtinProj k r (n + 1) g) ∈
        C'.ideal (Fin.last n).castSucc :=
      C'.t_mul_mem (polyArtinProj k r (n + 1) g) hproj_t
    rw [← hstep_prev.map_proj,
      Ideal.mem_map_iff_of_surjective (polyArtinProj k r n).toRingHom
        (polyArtinProj_surjective k r n)] at hprev_mem
    obtain ⟨f, hf, hfp⟩ := hprev_mem
    change polyArtinProj k r n f = polyArtinProj k r n (polyArtinProj k r (n + 1) g) at hfp
    have hdiff_proj : polyArtinProj k r n (polyArtinProj k r (n + 1) g - f) = 0 := by
      rw [map_sub, hfp, sub_self]
    obtain ⟨u, hu⟩ := (polyArtinProj_eq_zero_iff k r n _).mp hdiff_proj
    have hf_map : f ∈ (C.ideal (Fin.last (n + 2))).map (polyArtinProj k r (n + 1)).toRingHom := by
      rw [hstep.map_proj]; exact hf
    obtain ⟨fL, hfL, hfLp⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (polyArtinProj_surjective k r (n + 1))).mp hf_map
    let uL : PolyArtin k r (n + 2) :=
      MvPolynomial.C (artinT k (n + 2) ^ (n + 1)) * polyLiftBase k r (n + 2) u
    have hproj_diff2 : polyArtinProj k r (n + 1) (g - fL - uL) = 0 := by
      have huLp : polyArtinProj k r (n + 1) uL = polyMulTop k r n u := by
        simp only [uL, map_mul, polyArtinProj_C, map_pow, artinProj_artinT,
          polyArtinProj_polyLiftBase, polyMulTop_def]
      rw [map_sub, map_sub, hfLp, huLp, hu, sub_self]
    obtain ⟨v, hv⟩ := (polyArtinProj_eq_zero_iff k r (n + 1) _).mp hproj_diff2
    have hkill : MvPolynomial.C (artinT k (n + 2)) * (g - fL - uL) = 0 := by
      rw [hv, C_artinT_mul_polyMulTop]
    have htuL : MvPolynomial.C (artinT k (n + 2)) * uL = polyMulTop k r (n + 1) u := by
      rw [polyMulTop_def]
      simp only [uL, ← mul_assoc, ← map_mul, ← pow_succ']
    have htop_u : polyMulTop k r (n + 1) u = MvPolynomial.C (artinT k (n + 2)) * (g - fL) := by
      rw [← htuL]
      linear_combination -hkill
    have hu_base : u ∈ I_base := by
      rw [← hstep.mulTop_mem_iff, htop_u, mul_sub]
      exact sub_mem hg (Ideal.mul_mem_left _ _ hfL)
    have hmul_u_prev : polyMulTop k r n u ∈ C'.ideal (Fin.last (n + 1)) :=
      (hstep_prev.mulTop_mem_iff u).mpr hu_base
    have hg_eq : polyArtinProj k r (n + 1) g = f + polyMulTop k r n u := eq_add_of_sub_eq' hu
    change polyArtinProj k r (n + 1) g ∈ C'.ideal (Fin.last (n + 1))
    rw [hg_eq]
    exact add_mem hf hmul_u_prev

lemma FlatLiftChain.isFlatLift {I_base : Ideal (MvPolynomial (Fin r) k)} {n : ℕ}
    (C : FlatLiftChain I_base (n + 1)) :
    (polyArtinStep k r n).IsFlatLift I_base
      (C.ideal (Fin.last n).castSucc) (C.ideal (Fin.last (n + 1))) where
  map_proj := C.step_last.map_proj
  map_toBase := C.map_polyToBase (Fin.last (n + 1))
  mulTop_mem_iff := C.step_last.mulTop_mem_iff
  t_mul_mem := C.t_mul_mem

/-- Helper: `Localization.mk` with explicit `Submonoid.powers s` denominator `s ^ d`. -/
abbrev locMkPow {R : Type u} [CommRing R] (s a : R) (d : ℕ) : Localization.Away s :=
  Localization.mk a ((⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) ^ d)

lemma locMkPow_mul_algebraMap_pow {R : Type u} [CommRing R] (s a : R) (d : ℕ) :
    locMkPow s a d * algebraMap R (Localization.Away s) (s ^ d) =
      algebraMap R (Localization.Away s) a := by
  rw [locMkPow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

/-- Localized projection map `Q₁[1/s] → Qₙ[1/proj s]`. -/
def ArtinRingStep.awayProj (S : ArtinRingStep.{u}) (s : S.Q₁) :
    Localization.Away s →+* Localization.Away (S.proj s) :=
  IsLocalization.Away.lift s
    (g := (algebraMap S.Qₙ (Localization.Away (S.proj s))).comp S.proj)
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S.proj s))

/-- Localized augmentation map `Q₁[1/s] → Q₀[1/toBase s]`. -/
def ArtinRingStep.awayToBase (S : ArtinRingStep.{u}) (s : S.Q₁) :
    Localization.Away s →+* Localization.Away (S.toBase s) :=
  IsLocalization.Away.lift s
    (g := (algebraMap S.Q₀ (Localization.Away (S.toBase s))).comp S.toBase)
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S.toBase s))

lemma ArtinRingStep.awayProj_algebraMap (S : ArtinRingStep.{u}) (s : S.Q₁) (x : S.Q₁) :
    S.awayProj s (algebraMap S.Q₁ (Localization.Away s) x) =
      algebraMap S.Qₙ (Localization.Away (S.proj s)) (S.proj x) := by
  simp [ArtinRingStep.awayProj]

lemma ArtinRingStep.awayToBase_algebraMap (S : ArtinRingStep.{u}) (s : S.Q₁) (x : S.Q₁) :
    S.awayToBase s (algebraMap S.Q₁ (Localization.Away s) x) =
      algebraMap S.Q₀ (Localization.Away (S.toBase s)) (S.toBase x) := by
  simp [ArtinRingStep.awayToBase]

lemma ArtinRingStep.awayProj_mk (S : ArtinRingStep.{u}) (s : S.Q₁) (a : S.Q₁) (d : ℕ) :
    S.awayProj s (locMkPow s a d) = locMkPow (S.proj s) (S.proj a) d := by
  have hunit : IsUnit (algebraMap S.Qₙ (Localization.Away (S.proj s)) (S.proj s ^ d)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S.proj s)).pow d
  apply hunit.mul_right_cancel
  have h1 := congrArg (S.awayProj s) (locMkPow_mul_algebraMap_pow s a d)
  rw [map_mul, S.awayProj_algebraMap, S.awayProj_algebraMap, map_pow] at h1
  rw [h1, locMkPow_mul_algebraMap_pow]

lemma ArtinRingStep.awayToBase_mk (S : ArtinRingStep.{u}) (s : S.Q₁) (a : S.Q₁) (d : ℕ) :
    S.awayToBase s (locMkPow s a d) = locMkPow (S.toBase s) (S.toBase a) d := by
  have hunit : IsUnit (algebraMap S.Q₀ (Localization.Away (S.toBase s)) (S.toBase s ^ d)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S.toBase s)).pow d
  apply hunit.mul_right_cancel
  have h1 := congrArg (S.awayToBase s) (locMkPow_mul_algebraMap_pow s a d)
  rw [map_mul, S.awayToBase_algebraMap, S.awayToBase_algebraMap, map_pow] at h1
  rw [h1, locMkPow_mul_algebraMap_pow]

private lemma ArtinRingStep.awayMulTop_wd (S : ArtinRingStep.{u}) (s : S.Q₁)
    (f₁ f₂ : S.Q₀) (d₁ d₂ : ℕ)
    (h : locMkPow (S.toBase s) f₁ d₁ = locMkPow (S.toBase s) f₂ d₂) :
    locMkPow s (S.mulTop f₁) d₁ = locMkPow s (S.mulTop f₂) d₂ := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h ⊢
  obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := h
  refine ⟨⟨s ^ m, ⟨m, rfl⟩⟩, ?_⟩
  simp only [SubmonoidClass.coe_pow] at hm ⊢
  have hleft : s ^ m * (s ^ d₂ * S.mulTop f₁) =
      S.mulTop (S.toBase s ^ m * (S.toBase s ^ d₂ * f₁)) := by
    rw [S.mul_mulTop, S.mul_mulTop, map_pow, map_pow]
  have hright : s ^ m * (s ^ d₁ * S.mulTop f₂) =
      S.mulTop (S.toBase s ^ m * (S.toBase s ^ d₁ * f₂)) := by
    rw [S.mul_mulTop, S.mul_mulTop, map_pow, map_pow]
  rw [hleft, hright]
  congr 1

/-- Localized top-degree embedding `Q₀[1/toBase s] →+ Q₁[1/s]`. -/
def ArtinRingStep.awayMulTop (S : ArtinRingStep.{u}) (s : S.Q₁) :
    Localization.Away (S.toBase s) →+ Localization.Away s :=
  let s₀ := S.toBase s
  let mulTopFun : Localization.Away s₀ → Localization.Away s := fun x =>
    Localization.liftOn x (fun f d => locMkPow s (S.mulTop f) d.2.choose) <| by
      intro f₁ f₂ d₁ d₂ h
      apply S.awayMulTop_wd s
      have h1 : ((⟨s₀, Submonoid.mem_powers s₀⟩ : Submonoid.powers s₀) ^ d₁.2.choose) = d₁ :=
        Subtype.ext (by simp [d₁.2.choose_spec])
      have h2 : ((⟨s₀, Submonoid.mem_powers s₀⟩ : Submonoid.powers s₀) ^ d₂.2.choose) = d₂ :=
        Subtype.ext (by simp [d₂.2.choose_spec])
      rw [locMkPow, locMkPow, h1, h2]
      exact Localization.mk_eq_mk_iff.mpr h
  have hmulTop_mk : ∀ (f : S.Q₀) (d : ℕ),
      mulTopFun (locMkPow s₀ f d) = locMkPow s (S.mulTop f) d := fun f d => by
    dsimp only [mulTopFun]
    rw [locMkPow, Localization.liftOn_mk]
    apply S.awayMulTop_wd s
    set p : Submonoid.powers s₀ := (⟨s₀, Submonoid.mem_powers s₀⟩ : Submonoid.powers s₀) ^ d
    have hspec : S.toBase s ^ p.2.choose = S.toBase s ^ d := by
      simpa [p, s₀] using p.2.choose_spec
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [hspec]⟩
  { toFun := mulTopFun
    map_zero' := by
      have h0 : (0 : Localization.Away s₀) = locMkPow s₀ 0 0 := by
        simp [locMkPow, Localization.mk_zero]
      rw [h0, hmulTop_mk, map_zero, locMkPow, Localization.mk_zero]
    map_add' := fun x y => by
      refine Localization.induction_on₂ x y (fun a b => ?_)
      obtain ⟨d₁, hd₁⟩ := a.2.2
      obtain ⟨d₂, hd₂⟩ := b.2.2
      have ha : Localization.mk a.1 a.2 = locMkPow s₀ a.1 d₁ := by
        congr 1; exact Subtype.ext (by simpa using hd₁.symm)
      have hb : Localization.mk b.1 b.2 = locMkPow s₀ b.1 d₂ := by
        congr 1; exact Subtype.ext (by simpa using hd₂.symm)
      rw [ha, hb, Localization.add_mk, ← pow_add]
      change mulTopFun (locMkPow s₀ _ (d₁ + d₂)) =
        mulTopFun (locMkPow s₀ a.1 d₁) + mulTopFun (locMkPow s₀ b.1 d₂)
      rw [hmulTop_mk, hmulTop_mk, hmulTop_mk, Localization.add_mk, ← pow_add]
      congr 1
      simp only [SubmonoidClass.coe_pow]
      rw [map_add, S.mul_mulTop, S.mul_mulTop, map_pow, map_pow] }

lemma ArtinRingStep.awayMulTop_mk (S : ArtinRingStep.{u}) (s : S.Q₁) (f : S.Q₀) (d : ℕ) :
    S.awayMulTop s (locMkPow (S.toBase s) f d) = locMkPow s (S.mulTop f) d := by
  dsimp only [ArtinRingStep.awayMulTop, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [locMkPow, Localization.liftOn_mk]
  apply S.awayMulTop_wd s
  set p : Submonoid.powers (S.toBase s) :=
    (⟨S.toBase s, Submonoid.mem_powers (S.toBase s)⟩ : Submonoid.powers (S.toBase s)) ^ d
  have hspec : S.toBase s ^ p.2.choose = S.toBase s ^ d := by
    simpa [p] using p.2.choose_spec
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [hspec]⟩

/-- Localization of an `ArtinRingStep` away from an element `s : S.Q₁`. -/
abbrev ArtinRingStep.away (S : ArtinRingStep.{u}) (s : S.Q₁) : ArtinRingStep.{u} where
  Q₀ := Localization.Away (S.toBase s)
  Qₙ := Localization.Away (S.proj s)
  Q₁ := Localization.Away s
  proj := S.awayProj s
  toBase := S.awayToBase s
  mulTop := S.awayMulTop s
  t := algebraMap S.Q₁ (Localization.Away s) S.t
  proj_surj := fun y => by
    refine Localization.induction_on y (fun b => ?_)
    obtain ⟨d, hd⟩ := b.2.2
    obtain ⟨a, ha⟩ := S.proj_surj b.1
    refine ⟨locMkPow s a d, ?_⟩
    rw [S.awayProj_mk, ha, locMkPow]
    congr 1
    exact Subtype.ext (by simpa using hd)
  toBase_surj := fun y => by
    refine Localization.induction_on y (fun b => ?_)
    obtain ⟨d, hd⟩ := b.2.2
    obtain ⟨a, ha⟩ := S.toBase_surj b.1
    refine ⟨locMkPow s a d, ?_⟩
    rw [S.awayToBase_mk, ha, locMkPow]
    congr 1
    exact Subtype.ext (by simpa using hd)
  mulTop_inj := fun x y hxy => by
    refine Localization.induction_on₂ x y (fun a b hxy => ?_) hxy
    obtain ⟨d₁, hd₁⟩ := a.2.2
    obtain ⟨d₂, hd₂⟩ := b.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow (S.toBase s) a.1 d₁ := by
      congr 1; exact Subtype.ext (by simpa using hd₁.symm)
    have hb : Localization.mk b.1 b.2 = locMkPow (S.toBase s) b.1 d₂ := by
      congr 1; exact Subtype.ext (by simpa using hd₂.symm)
    rw [ha, hb, S.awayMulTop_mk, S.awayMulTop_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := hxy
    simp only [SubmonoidClass.coe_pow] at hm
    have hleft : s ^ m * (s ^ d₂ * S.mulTop a.1) =
        S.mulTop (S.toBase s ^ m * (S.toBase s ^ d₂ * a.1)) := by
      rw [S.mul_mulTop, S.mul_mulTop, map_pow, map_pow]
    have hright : s ^ m * (s ^ d₁ * S.mulTop b.1) =
        S.mulTop (S.toBase s ^ m * (S.toBase s ^ d₁ * b.1)) := by
      rw [S.mul_mulTop, S.mul_mulTop, map_pow, map_pow]
    rw [hleft, hright] at hm
    have heq := S.mulTop_inj hm
    rw [ha, hb, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨S.toBase s ^ m, ⟨m, rfl⟩⟩, ?_⟩
    simp only [SubmonoidClass.coe_pow]
    simpa [mul_comm, mul_left_comm, mul_assoc] using heq
  proj_eq_zero_iff := fun g => by
    refine Localization.induction_on g (fun a => ?_)
    obtain ⟨d, hd⟩ := a.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow s a.1 d := by
      congr 1; exact Subtype.ext (by simpa using hd.symm)
    rw [ha, S.awayProj_mk]
    constructor
    · intro h0
      rw [← Localization.mk_zero (1 : Submonoid.powers (S.proj s)),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
      obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := h0
      simp only [SubmonoidClass.coe_pow, Submonoid.coe_one, one_mul, mul_zero] at hm
      have hpm : S.proj (s ^ m * a.1) = 0 := by
        rw [map_mul, map_pow]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hm
      obtain ⟨f, hf⟩ := (S.proj_eq_zero_iff _).mp hpm
      refine ⟨locMkPow (S.toBase s) f (m + d), ?_⟩
      rw [S.awayMulTop_mk, ← hf, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [pow_add, mul_comm, mul_left_comm]⟩
    · rintro ⟨x, hx⟩
      have hp := congrArg (S.awayProj s) hx
      rw [S.awayProj_mk] at hp
      rw [hp]
      refine Localization.induction_on x (fun b => ?_)
      obtain ⟨e, he⟩ := b.2.2
      have hb : Localization.mk b.1 b.2 = locMkPow (S.toBase s) b.1 e := by
        congr 1; exact Subtype.ext (by simpa using he.symm)
      rw [hb, S.awayMulTop_mk, S.awayProj_mk, (S.proj_eq_zero_iff _).mpr ⟨b.1, rfl⟩,
        locMkPow, Localization.mk_zero]
  mul_mulTop := fun x y => by
    refine Localization.induction_on x fun a => Localization.induction_on y fun b => ?_
    obtain ⟨d₁, hd₁⟩ := a.2.2
    obtain ⟨d₂, hd₂⟩ := b.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow s a.1 d₁ := by
      congr 1; exact Subtype.ext (by simpa using hd₁.symm)
    have hb : Localization.mk b.1 b.2 = locMkPow (S.toBase s) b.1 d₂ := by
      congr 1; exact Subtype.ext (by simpa using hd₂.symm)
    rw [ha, hb, S.awayToBase_mk, S.awayMulTop_mk, Localization.mk_mul, Localization.mk_mul,
      ← pow_add, ← pow_add]
    change locMkPow s _ (d₁ + d₂) = S.awayMulTop s (locMkPow (S.toBase s) _ (d₁ + d₂))
    rw [S.awayMulTop_mk, S.mul_mulTop]
  toBase_mulTop := fun x => by
    refine Localization.induction_on x (fun b => ?_)
    obtain ⟨d, hd⟩ := b.2.2
    have hb : Localization.mk b.1 b.2 = locMkPow (S.toBase s) b.1 d := by
      congr 1; exact Subtype.ext (by simpa using hd.symm)
    rw [hb, S.awayMulTop_mk, S.awayToBase_mk, S.toBase_mulTop, locMkPow, Localization.mk_zero]
  toBase_t := by
    rw [S.awayToBase_algebraMap, S.toBase_t, map_zero]
  toBase_eq_zero_iff := fun g => by
    refine Localization.induction_on g (fun a => ?_)
    obtain ⟨d, hd⟩ := a.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow s a.1 d := by
      congr 1; exact Subtype.ext (by simpa using hd.symm)
    rw [ha, S.awayToBase_mk]
    constructor
    · intro h0
      rw [← Localization.mk_zero (1 : Submonoid.powers (S.toBase s)),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
      obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := h0
      simp only [SubmonoidClass.coe_pow, Submonoid.coe_one, one_mul, mul_zero] at hm
      have hbm : S.toBase (s ^ m * a.1) = 0 := by
        rw [map_mul, map_pow]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hm
      obtain ⟨h, hh⟩ := (S.toBase_eq_zero_iff _).mp hbm
      refine ⟨locMkPow s h (m + d), ?_⟩
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, ← hh,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [pow_add, mul_comm, mul_left_comm]⟩
    · rintro ⟨y, hy⟩
      have hb := congrArg (S.awayToBase s) hy
      rw [S.awayToBase_mk] at hb
      rw [hb, map_mul, S.awayToBase_algebraMap, S.toBase_t, map_zero, zero_mul]

lemma ArtinRingStep.away_proj_algebraMap (S : ArtinRingStep.{u}) (s : S.Q₁) (x : S.Q₁) :
    (S.away s).proj (algebraMap S.Q₁ (Localization.Away s) x) =
      algebraMap S.Qₙ (Localization.Away (S.proj s)) (S.proj x) :=
  S.awayProj_algebraMap s x

lemma ArtinRingStep.away_toBase_algebraMap (S : ArtinRingStep.{u}) (s : S.Q₁) (x : S.Q₁) :
    (S.away s).toBase (algebraMap S.Q₁ (Localization.Away s) x) =
      algebraMap S.Q₀ (Localization.Away (S.toBase s)) (S.toBase x) :=
  S.awayToBase_algebraMap s x

lemma ArtinRingStep.away_mulTop_mk (S : ArtinRingStep.{u}) (s : S.Q₁) (f : S.Q₀) (d : ℕ) :
    (S.away s).mulTop (locMkPow (S.toBase s) f d) = locMkPow s (S.mulTop f) d :=
  S.awayMulTop_mk s f d

lemma ArtinRingStep.away_proj_mk (S : ArtinRingStep.{u}) (s : S.Q₁) (a : S.Q₁) (d : ℕ) :
    (S.away s).proj (locMkPow s a d) = locMkPow (S.proj s) (S.proj a) d :=
  S.awayProj_mk s a d

/-- Localization away from `s` preserves `IsFlatLift`. -/
lemma ArtinRingStep.isFlatLift_away (S : ArtinRingStep.{u}) (s : S.Q₁) {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) :
    (S.away s).IsFlatLift
      (I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s))))
      (Iₙ.map (algebraMap S.Qₙ (Localization.Away (S.proj s))))
      (I₁.map (algebraMap S.Q₁ (Localization.Away s))) := by
  let s₀ := S.toBase s
  let sₙ := S.proj s
  have hproj_comp : (S.away s).proj.comp (algebraMap S.Q₁ (Localization.Away s)) =
      (algebraMap S.Qₙ (Localization.Away sₙ)).comp S.proj :=
    RingHom.ext fun x => S.away_proj_algebraMap s x
  have htoBase_comp : (S.away s).toBase.comp (algebraMap S.Q₁ (Localization.Away s)) =
      (algebraMap S.Q₀ (Localization.Away s₀)).comp S.toBase :=
    RingHom.ext fun x => S.away_toBase_algebraMap s x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ideal.map_map, hproj_comp, ← Ideal.map_map, hflat.map_proj]
  · rw [Ideal.map_map, htoBase_comp, ← Ideal.map_map, hflat.map_toBase]
  · intro x
    refine Localization.induction_on x (fun a => ?_)
    obtain ⟨d, hd⟩ := a.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow s₀ a.1 d := by
      congr 1; exact Subtype.ext (by simpa using hd.symm)
    rw [ha, S.away_mulTop_mk s a.1 d]
    constructor
    · intro hmem
      obtain ⟨⟨⟨r, hr⟩, ⟨_, ⟨m, rfl⟩⟩⟩, hrm⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) (Localization.Away s)).mp hmem
      dsimp only at hrm
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hrm
      obtain ⟨⟨_, ⟨p, rfl⟩⟩, hpm⟩ := hrm
      simp only [SubmonoidClass.coe_pow, Submonoid.coe_one, one_mul] at hpm
      have hmul_I1 : S.mulTop (s₀ ^ (p + m) * a.1) ∈ I₁ := by
        have h1 : S.mulTop (s₀ ^ (p + m) * a.1) = s ^ p * (s ^ m * S.mulTop a.1) := by
          rw [S.mul_mulTop, S.mul_mulTop, map_pow, map_pow, pow_add, mul_assoc]
        rw [h1]
        have h2 : s ^ p * (s ^ m * S.mulTop a.1) = s ^ p * (s ^ d * r) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hpm
        rw [h2]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hr)
      have hbase_mem : s₀ ^ (p + m) * a.1 ∈ I₀ := (hflat.mulTop_mem_iff _).mp hmul_I1
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s₀) (Localization.Away s₀)]
      refine ⟨⟨⟨s₀ ^ (p + m) * a.1, hbase_mem⟩,
        (⟨s₀, Submonoid.mem_powers s₀⟩ : Submonoid.powers s₀) ^ (p + m + d)⟩, ?_⟩
      dsimp only
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [pow_add, mul_comm, mul_left_comm]⟩
    · intro hmem
      obtain ⟨⟨⟨r, hr⟩, ⟨_, ⟨m, rfl⟩⟩⟩, hrm⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s₀) (Localization.Away s₀)).mp hmem
      dsimp only at hrm
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hrm
      obtain ⟨⟨_, ⟨p, rfl⟩⟩, hpm⟩ := hrm
      simp only [SubmonoidClass.coe_pow, Submonoid.coe_one, one_mul] at hpm
      have hmul_I1 : S.mulTop (s₀ ^ (p + m) * a.1) ∈ I₁ := by
        rw [hflat.mulTop_mem_iff]
        have h1 : s₀ ^ (p + m) * a.1 = s₀ ^ p * (s₀ ^ d * r) := by
          simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hpm
        rw [h1]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hr)
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) (Localization.Away s)]
      refine ⟨⟨⟨S.mulTop (s₀ ^ (p + m) * a.1), hmul_I1⟩,
        (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) ^ (p + m + d)⟩, ?_⟩
      dsimp only
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul, SubmonoidClass.coe_pow]
      rw [mul_comm (S.mulTop a.1), S.mul_mulTop, S.mul_mulTop, map_pow, map_pow]
      congr 1
      rw [pow_add, pow_add]
      ring
  · intro g hg
    refine Localization.induction_on g (fun a hg => ?_) hg
    obtain ⟨d, hd⟩ := a.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow s a.1 d := by
      congr 1; exact Subtype.ext (by simpa using hd.symm)
    rw [ha] at hg ⊢
    obtain ⟨⟨⟨r, hr⟩, ⟨_, ⟨m, rfl⟩⟩⟩, hrm⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) (Localization.Away s)).mp hg
    dsimp only at hrm
    change algebraMap S.Q₁ (Localization.Away s) S.t * locMkPow s a.1 d *
      algebraMap S.Q₁ (Localization.Away s) (s ^ m) =
      algebraMap S.Q₁ (Localization.Away s) r at hrm
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_mul,
      one_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hrm
    obtain ⟨⟨_, ⟨p, rfl⟩⟩, hpm⟩ := hrm
    simp only [SubmonoidClass.coe_pow, Submonoid.coe_one, one_mul] at hpm
    have htm : S.t * (s ^ (p + m) * a.1) ∈ I₁ := by
      have h1 : S.t * (s ^ (p + m) * a.1) = s ^ p * (s ^ d * r) := by
        simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hpm
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hr)
    have hproj_mem : S.proj (s ^ (p + m) * a.1) ∈ Iₙ := hflat.t_mul_mem _ htm
    rw [S.away_proj_mk s a.1 d,
      IsLocalization.mem_map_algebraMap_iff (Submonoid.powers sₙ) (Localization.Away sₙ)]
    refine ⟨⟨⟨S.proj (s ^ (p + m) * a.1), hproj_mem⟩,
      (⟨sₙ, Submonoid.mem_powers sₙ⟩ : Submonoid.powers sₙ) ^ (p + m + d)⟩, ?_⟩
    dsimp only
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, mul_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [sₙ, map_mul, map_pow, pow_add, mul_comm, mul_left_comm]⟩

/-- Compatibility of `torsorAct` with localization away from `s`: if `ξ_loc` is the localized
normal-bundle section of `ξ`, then `(S.torsorAct I₀ ξ I₁).map (algebraMap) = (S.away s).torsorAct
(I₀.map _) ξ_loc (I₁.map _)`. -/
lemma ArtinRingStep.torsorAct_map_away (S : ArtinRingStep.{u}) (s : S.Q₁)
    {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁}
    (hflat : S.IsFlatLift I₀ Iₙ I₁)
    (ξ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀)
    (ξ_loc : (I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s)))).Cotangent
      →ₗ[Localization.Away (S.toBase s) ⧸
        I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s)))]
      (Localization.Away (S.toBase s) ⧸
        I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s)))))
    (hξ_compat : ∀ (a : I₀),
      ξ_loc ((I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s)))).toCotangent
        ⟨algebraMap S.Q₀ (Localization.Away (S.toBase s)) a.1, Ideal.mem_map_of_mem _ a.2⟩) =
      Ideal.Quotient.lift I₀ ((Ideal.Quotient.mk _).comp (algebraMap S.Q₀ _))
        (fun x hx => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem _ hx)
        (ξ (I₀.toCotangent a))) :
    (S.torsorAct I₀ ξ I₁).map (algebraMap S.Q₁ (Localization.Away s)) =
      (S.away s).torsorAct (I₀.map (algebraMap S.Q₀ (Localization.Away (S.toBase s))))
        ξ_loc (I₁.map (algebraMap S.Q₁ (Localization.Away s))) := by
  let s₀ := S.toBase s
  let I₀_loc := I₀.map (algebraMap S.Q₀ (Localization.Away s₀))
  let I₁_loc := I₁.map (algebraMap S.Q₁ (Localization.Away s))
  let qBase : (S.Q₀ ⧸ I₀) →+* (Localization.Away s₀ ⧸ I₀_loc) :=
    Ideal.Quotient.lift I₀ ((Ideal.Quotient.mk I₀_loc).comp (algebraMap S.Q₀ _))
      (fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx)
  have hle : (S.torsorAct I₀ ξ I₁).map (algebraMap S.Q₁ (Localization.Away s)) ≤
      (S.away s).torsorAct I₀_loc ξ_loc I₁_loc := by
    rw [Ideal.map_le_iff_le_comap]
    rintro g ⟨f, hf, hf0, h, rfl, hh⟩
    change algebraMap S.Q₁ (Localization.Away s) (f + S.mulTop h) ∈
      (S.away s).torsorAct I₀_loc ξ_loc I₁_loc
    have hmul_alg : (S.away s).mulTop (algebraMap S.Q₀ (Localization.Away s₀) h) =
        algebraMap S.Q₁ (Localization.Away s) (S.mulTop h) := by
      have h0 : algebraMap S.Q₀ (Localization.Away s₀) h = locMkPow s₀ h 0 := by
        simpa [locMkPow, pow_zero] using (Localization.mk_one_eq_algebraMap h).symm
      rw [h0, S.away_mulTop_mk s h 0]
      simpa [locMkPow, pow_zero] using Localization.mk_one_eq_algebraMap (S.mulTop h)
    have hbase_alg : (S.away s).toBase (algebraMap S.Q₁ (Localization.Away s) f) =
        algebraMap S.Q₀ (Localization.Away s₀) (S.toBase f) := S.away_toBase_algebraMap s f
    refine ⟨algebraMap S.Q₁ _ f, Ideal.mem_map_of_mem _ hf,
      hbase_alg ▸ Ideal.mem_map_of_mem _ hf0, algebraMap S.Q₀ _ h, by rw [map_add, hmul_alg], ?_⟩
    have hsub : (⟨(S.away s).toBase (algebraMap S.Q₁ _ f), hbase_alg ▸ Ideal.mem_map_of_mem _ hf0⟩ :
        I₀_loc) = ⟨algebraMap S.Q₀ _ (S.toBase f), Ideal.mem_map_of_mem _ hf0⟩ :=
      Subtype.ext hbase_alg
    rw [hsub, hξ_compat ⟨S.toBase f, hf0⟩]
    have hq : Ideal.Quotient.mk I₀_loc (algebraMap S.Q₀ _ h) = qBase (Ideal.Quotient.mk I₀ h) := rfl
    rw [hq, hh, map_neg]
  have heq_of_le : ∀ {J₁ J₂ : Ideal (S.away s).Q₁},
      (S.away s).IsFlatLift I₀_loc (Iₙ.map (algebraMap S.Qₙ (Localization.Away (S.proj s)))) J₁ →
      (S.away s).IsFlatLift I₀_loc (Iₙ.map (algebraMap S.Qₙ (Localization.Away (S.proj s)))) J₂ →
      J₁ ≤ J₂ → J₁ = J₂ := by
    intro J₁ J₂ h1 h2 h12
    refine le_antisymm h12 ?_
    intro g hg
    have hgp : (S.away s).proj g ∈ J₁.map (S.away s).proj := by
      rw [h1.map_proj, ← h2.map_proj]
      exact Ideal.mem_map_of_mem _ hg
    obtain ⟨g', hg', hgp'⟩ := (Ideal.mem_map_iff_of_surjective _ (S.away s).proj_surj).mp hgp
    have h0 : (S.away s).proj (g - g') = 0 := by rw [map_sub, hgp', sub_self]
    obtain ⟨u, hu⟩ := ((S.away s).proj_eq_zero_iff _).mp h0
    have hu_mem : u ∈ I₀_loc := by
      rw [← h2.mulTop_mem_iff, ← hu]
      exact sub_mem hg (h12 hg')
    have hgeq : g = g' + (S.away s).mulTop u := eq_add_of_sub_eq' hu
    rw [hgeq]
    exact add_mem hg' ((h1.mulTop_mem_iff u).mpr hu_mem)
  exact heq_of_le (S.isFlatLift_away s (S.torsorAct_isFlatLift hflat ξ))
    ((S.away s).torsorAct_isFlatLift (S.isFlatLift_away s hflat) ξ_loc) hle

/-- Equivalence of `ArtinRingStep`s preserves `torsorAct`. -/
lemma ArtinRingStep.torsorAct_map_equiv {S S' : ArtinRingStep.{u}}
    (e₀ : S.Q₀ ≃+* S'.Q₀) (e₁ : S.Q₁ ≃+* S'.Q₁)
    (hbase : ∀ x, S'.toBase (e₁ x) = e₀ (S.toBase x))
    (hmul : ∀ f, e₁ (S.mulTop f) = S'.mulTop (e₀ f))
    {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁}
    (hflat : S.IsFlatLift I₀ Iₙ I₁)
    (ξ : I₀.Cotangent →ₗ[S.Q₀ ⧸ I₀] S.Q₀ ⧸ I₀)
    (ξ' : (I₀.map e₀.toRingHom).Cotangent →ₗ[S'.Q₀ ⧸ I₀.map e₀.toRingHom]
      (S'.Q₀ ⧸ I₀.map e₀.toRingHom))
    (hξ : ∀ a : I₀,
      ξ' ((I₀.map e₀.toRingHom).toCotangent ⟨e₀ a.1, Ideal.mem_map_of_mem _ a.2⟩) =
        Ideal.quotientEquiv I₀ (I₀.map e₀.toRingHom) e₀ rfl (ξ (I₀.toCotangent a))) :
    (S.torsorAct I₀ ξ I₁).map e₁.toRingHom =
      S'.torsorAct (I₀.map e₀.toRingHom) ξ' (I₁.map e₁.toRingHom) := by
  let I₀' := I₀.map e₀.toRingHom
  let I₁' := I₁.map e₁.toRingHom
  ext g
  rw [Ideal.mem_map_iff_of_surjective e₁.toRingHom e₁.surjective]
  constructor
  · rintro ⟨_, ⟨f, hf, hf0, h, rfl, hh⟩, rfl⟩
    refine ⟨e₁ f, Ideal.mem_map_of_mem _ hf,
      by rw [hbase]; exact Ideal.mem_map_of_mem _ hf0, e₀ h, ?_, ?_⟩
    · change e₁ (f + S.mulTop h) = e₁ f + S'.mulTop (e₀ h)
      rw [map_add, hmul]
    · have hsub : (⟨S'.toBase (e₁ f), by rw [hbase]; exact Ideal.mem_map_of_mem _ hf0⟩ : I₀') =
          ⟨e₀ (S.toBase f), Ideal.mem_map_of_mem _ hf0⟩ := Subtype.ext (hbase f)
      rw [hsub, hξ ⟨S.toBase f, hf0⟩]
      have hq : Ideal.Quotient.mk I₀' (e₀ h) =
          Ideal.quotientEquiv I₀ I₀' e₀ rfl (Ideal.Quotient.mk I₀ h) := rfl
      rw [hq, hh, map_neg]
  · rintro ⟨f', hf', hf'0, h', rfl, hh'⟩
    rw [Ideal.mem_map_iff_of_surjective e₁.toRingHom e₁.surjective] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    obtain ⟨h, rfl⟩ := e₀.surjective h'
    have hf0 : S.toBase f ∈ I₀ := hflat.map_toBase ▸ Ideal.mem_map_of_mem _ hf
    refine ⟨f + S.mulTop h, ⟨f, hf, hf0, h, rfl, ?_⟩, ?_⟩
    · apply (Ideal.quotientEquiv I₀ I₀' e₀ rfl).injective
      have hsub : (⟨S'.toBase (e₁.toRingHom f), hf'0⟩ : I₀') =
          ⟨e₀ (S.toBase f), Ideal.mem_map_of_mem _ hf0⟩ := Subtype.ext (hbase f)
      rw [hsub, hξ ⟨S.toBase f, hf0⟩] at hh'
      change Ideal.Quotient.mk I₀' (e₀ h) = _
      rw [map_neg]
      exact hh'
    · change e₁ (f + S.mulTop h) = e₁ f + S'.mulTop (e₀ h)
      rw [map_add, hmul]

/-- The trivial first-order lift `I_base * P_1` of `I_base` to `PolyArtin k r 1`. -/
def trivialFirstOrderLift (I_base : Ideal (MvPolynomial (Fin r) k)) :
    Ideal (PolyArtin k r 1) :=
  I_base.map (polyLiftBase k r 1).toRingHom

@[simp]
lemma trivialFirstOrderLift_def (I_base : Ideal (MvPolynomial (Fin r) k)) :
    trivialFirstOrderLift I_base = I_base.map (polyLiftBase k r 1).toRingHom := rfl

lemma trivialFirstOrderLift_isFlatLiftStep (I_base : Ideal (MvPolynomial (Fin r) k)) :
    IsFlatLiftStep I_base 0 ((FlatLiftChain.base I_base).ideal 0)
      (trivialFirstOrderLift I_base) where
  map_proj := by
    rw [trivialFirstOrderLift, Ideal.map_map]
    change I_base.map _ = I_base.map (polyArtinZeroEquiv k r).symm.toRingHom
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      have hL : ((polyArtinProj k r 0).toRingHom.comp (polyLiftBase k r 1).toRingHom)
          (MvPolynomial.C c) = MvPolynomial.C (artinProj k 0 (algebraMap k (ArtinRing k 1) c)) := by
        change polyArtinProj k r 0 (polyLiftBase k r 1 (MvPolynomial.C c)) = _
        rw [polyLiftBase_C, polyArtinProj_C]
      have hR : (polyArtinZeroEquiv k r).symm.toRingHom (MvPolynomial.C c) =
          MvPolynomial.C ((artinZeroEquiv k).symm c) :=
        polyArtinZeroEquiv_symm_C k r c
      rw [hL, hR]
      congr 1
      apply (artinZeroEquiv k).injective
      rw [AlgEquiv.apply_symm_apply]
      change artinToField k 0 (artinProj k 0 (algebraMap k (ArtinRing k 1) c)) = c
      rw [artinToField_artinProj, AlgHom.commutes]
      rfl
    · intro i
      change polyArtinProj k r 0 (polyLiftBase k r 1 (MvPolynomial.X i)) =
        (polyArtinZeroEquiv k r).symm (MvPolynomial.X i)
      rw [polyLiftBase_X, polyArtinProj_X, polyArtinZeroEquiv_symm_X]
  mulTop_mem_iff := fun f => by
    constructor
    · intro hf
      let artinCoeff1Fun : ArtinRing k 1 → k := fun x =>
        Quotient.liftOn' x (fun p => PowerSeries.coeff 1 p) <| by
          intro p q hpq
          have hsub : p - q ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (1 + 1)} :=
            (Submodule.quotientRel_def _).mp hpq
          rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hsub
          have h0 := hsub 1 (by omega)
          rw [map_sub, sub_eq_zero] at h0
          exact h0
      let artinCoeff1 : ArtinRing k 1 →ₗ[k] k :=
        { toFun := artinCoeff1Fun
          map_add' := fun x y => by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
            change PowerSeries.coeff 1 (p + q) = PowerSeries.coeff 1 p + PowerSeries.coeff 1 q
            exact map_add _ _ _
          map_smul' := fun c x => by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            have hsmul : c • Ideal.Quotient.mk
                (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (1 + 1)}) p =
                Ideal.Quotient.mk _ (PowerSeries.C c * p) := by
              rw [Algebra.smul_def]
              exact (map_mul (Ideal.Quotient.mk _) (PowerSeries.C c) p).symm
            rw [hsmul]
            change PowerSeries.coeff 1 (PowerSeries.C c * p) = c * PowerSeries.coeff 1 p
            rw [PowerSeries.coeff_C_mul] }
      have hartinCoeff1_mk : ∀ p : PowerSeries k,
          artinCoeff1 (Ideal.Quotient.mk _ p) = PowerSeries.coeff 1 p := fun _ => rfl
      have hartinCoeff1_alg : ∀ c : k,
          artinCoeff1 (algebraMap k (ArtinRing k 1) c) = 0 := fun c => by
        change artinCoeff1 (Ideal.Quotient.mk _ (PowerSeries.C c)) = 0
        rw [hartinCoeff1_mk, PowerSeries.coeff_C, ite_eq_right_iff]
        intro h; exact absurd h one_ne_zero
      have hartinCoeff1_t : ∀ c : k,
          artinCoeff1 (artinT k 1 * algebraMap k (ArtinRing k 1) c) = c := fun c => by
        change artinCoeff1 (Ideal.Quotient.mk _ (PowerSeries.X * PowerSeries.C c)) = c
        rw [hartinCoeff1_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
      have hterm : ∀ (p : PolyArtin k r 1) (d : Fin r →₀ ℕ),
          (if d ∈ p.support then artinCoeff1 (p.coeff d) else 0) = artinCoeff1 (p.coeff d) := by
        intro p d
        split_ifs with h
        · rfl
        · rw [MvPolynomial.mem_support_iff, not_not] at h
          rw [h, map_zero]
      let coeffT : PolyArtin k r 1 →ₗ[k] MvPolynomial (Fin r) k :=
        { toFun := fun p => ∑ d ∈ p.support, MvPolynomial.monomial d (artinCoeff1 (p.coeff d))
          map_add' := fun p q => by
            ext d
            conv_rhs => rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
            simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
            rw [hterm (p + q) d, hterm p d, hterm q d, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, map_add]
          map_smul' := fun c p => by
            ext d
            rw [RingHom.id_apply, MvPolynomial.coeff_smul, smul_eq_mul]
            simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
            rw [hterm (c • p) d, hterm p d, MvPolynomial.coeff_smul, map_smul, smul_eq_mul] }
      have hcoeffT_coeff : ∀ (p : PolyArtin k r 1) (d : Fin r →₀ ℕ),
          (coeffT p).coeff d = artinCoeff1 (p.coeff d) := fun p d => by
        change (∑ e ∈ p.support, MvPolynomial.monomial e (artinCoeff1 (p.coeff e))).coeff d = _
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        exact hterm p d
      have hcoeffT_top : ∀ g : MvPolynomial (Fin r) k,
          coeffT (polyMulTop k r 0 g) = g := fun g => by
        ext d
        rw [hcoeffT_coeff, polyMulTop_def]
        change artinCoeff1 ((MvPolynomial.C (artinT k 1 ^ 1) * polyLiftBase k r 1 g).coeff d) = _
        rw [pow_one, MvPolynomial.coeff_C_mul, polyLiftBase_coeff]
        exact hartinCoeff1_t (g.coeff d)
      have hcoeffT_mem : ∀ p ∈ trivialFirstOrderLift I_base, coeffT p ∈ I_base := by
        intro p hp
        refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
          (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2) ?_ hp
        · rintro _ ⟨g, _, rfl⟩
          have h0 : coeffT (polyLiftBase k r 1 g) = 0 := by
            ext d
            rw [hcoeffT_coeff, AddMonoidAlgebra.coeff_zero, polyLiftBase_coeff]
            exact hartinCoeff1_alg (g.coeff d)
          change coeffT (polyLiftBase k r 1 g) ∈ I_base
          rw [h0]
          exact zero_mem _
        · intro a q hq hqI
          have hproj_a :
              polyArtinProj k r 0 (a - polyLiftBase k r 1 (polyToBase k r 1 a)) = 0 := by
            apply (polyArtinZeroEquiv k r).injective
            rw [map_zero, polyArtinZeroEquiv_apply, polyToBase_polyArtinProj, map_sub,
              polyToBase_polyLiftBase, sub_self]
          obtain ⟨b, hb⟩ := (polyArtinProj_eq_zero_iff k r 0 _).mp hproj_a
          have ha_eq : a = polyLiftBase k r 1 (polyToBase k r 1 a) + polyMulTop k r 0 b :=
            eq_add_of_sub_eq' hb
          have hq_base : polyToBase k r 1 q ∈ I_base := by
            have hmap : (trivialFirstOrderLift I_base).map (polyToBase k r 1).toRingHom =
                I_base := by
              rw [trivialFirstOrderLift, Ideal.map_map]
              have hcomp : (polyToBase k r 1).toRingHom.comp (polyLiftBase k r 1).toRingHom =
                  RingHom.id _ :=
                RingHom.ext fun x => polyToBase_polyLiftBase k r 1 x
              rw [hcomp, Ideal.map_id]
            rw [← hmap]
            exact Ideal.mem_map_of_mem _ hq
          have hmul_coeff : coeffT (a • q) =
              polyToBase k r 1 a * coeffT q + b * polyToBase k r 1 q := by
            conv_lhs => rw [smul_eq_mul, ha_eq]
            rw [add_mul, map_add, mul_comm (polyMulTop k r 0 b),
              polyMulTop_mul_left, hcoeffT_top, mul_comm (polyToBase k r 1 q) b]
            congr 1
            have hlift_mul : ∀ (u : MvPolynomial (Fin r) k) (q' : PolyArtin k r 1),
                coeffT (polyLiftBase k r 1 u * q') = u * coeffT q' := by
              intro u
              induction u using MvPolynomial.induction_on with
              | C c =>
                intro q'
                have : polyLiftBase k r 1 (MvPolynomial.C c) * q' = c • q' := by
                  rw [polyLiftBase_C, Algebra.smul_def,
                    IsScalarTower.algebraMap_apply k (ArtinRing k 1) (PolyArtin k r 1),
                    MvPolynomial.algebraMap_eq]
                rw [this, map_smul, MvPolynomial.C_mul']
              | add u₁ u₂ hu₁ hu₂ =>
                intro q'
                rw [map_add, add_mul, map_add, hu₁, hu₂, add_mul]
              | mul_X u₁ i hu₁ =>
                intro q'
                rw [map_mul (polyLiftBase k r 1), mul_assoc, hu₁, mul_assoc]
                congr 1
                ext d
                rw [hcoeffT_coeff, polyLiftBase_X, MvPolynomial.coeff_X_mul',
                  MvPolynomial.coeff_X_mul']
                split_ifs with h
                · exact (hcoeffT_coeff q' _).symm
                · exact map_zero artinCoeff1
            exact hlift_mul (polyToBase k r 1 a) q
          rw [hmul_coeff]
          exact add_mem (Ideal.mul_mem_left _ _ hqI) (Ideal.mul_mem_left _ _ hq_base)
      rw [← hcoeffT_top f]
      exact hcoeffT_mem _ hf
    · intro hf
      have hmul : polyMulTop k r 0 f =
          MvPolynomial.C (artinT k 1) * polyLiftBase k r 1 f := by
        rw [polyMulTop_def]
        change MvPolynomial.C (artinT k 1 ^ 1) * polyLiftBase k r 1 f = _
        rw [pow_one]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hf)

/-- The first-order deformation ideal `firstOrderLift I_base ξ ◁ P_1` determined by a normal
section `ξ : I_base.Cotangent →ₗ[B₀] B₀`. Every `g ∈ I_base` admits a lift
`polyLiftBase k r 1 g + polyMulTop k r 0 h ∈ firstOrderLift I_base ξ` with
`mk h = -ξ (toCotangent g)`. -/
def firstOrderLift (I_base : Ideal (MvPolynomial (Fin r) k))
    (ξ : I_base.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I_base] MvPolynomial (Fin r) k ⧸ I_base) :
    Ideal (PolyArtin k r 1) :=
  (polyArtinStep k r 0).torsorAct I_base ξ (trivialFirstOrderLift I_base)

@[simp]
lemma firstOrderLift_def (I_base : Ideal (MvPolynomial (Fin r) k))
    (ξ : I_base.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I_base] MvPolynomial (Fin r) k ⧸ I_base) :
    firstOrderLift I_base ξ =
      (polyArtinStep k r 0).torsorAct I_base ξ (trivialFirstOrderLift I_base) := rfl

lemma firstOrderLift_isFlatLiftStep (I_base : Ideal (MvPolynomial (Fin r) k))
    (ξ : I_base.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I_base] MvPolynomial (Fin r) k ⧸ I_base) :
    IsFlatLiftStep I_base 0 ((FlatLiftChain.base I_base).ideal 0)
      (firstOrderLift I_base ξ) := by
  let C1 : FlatLiftChain I_base 1 :=
    (FlatLiftChain.base I_base).extend (trivialFirstOrderLift I_base)
      (trivialFirstOrderLift_isFlatLiftStep I_base)
  have hflat : (polyArtinStep k r 0).IsFlatLift I_base ((FlatLiftChain.base I_base).ideal 0)
      (trivialFirstOrderLift I_base) := C1.isFlatLift
  have hact := (polyArtinStep k r 0).torsorAct_isFlatLift hflat ξ
  exact ⟨hact.map_proj, hact.mulTop_mem_iff⟩

/-- **First-order coefficient identity**: for `g ∈ I_base` and `gL ∈ firstOrderLift I_base ξ`
with `polyToBase gL = g`, writing `gL = polyLiftBase g + polyMulTop 0 h` gives
`Ideal.Quotient.mk I_base h = -ξ (I_base.toCotangent ⟨g, hg⟩)`. -/
lemma firstOrderLift_coeff_eq {I_base : Ideal (MvPolynomial (Fin r) k)}
    (ξ : I_base.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I_base] MvPolynomial (Fin r) k ⧸ I_base)
    {g : MvPolynomial (Fin r) k} (hg : g ∈ I_base) {h : MvPolynomial (Fin r) k}
    (hmem : polyLiftBase k r 1 g + polyMulTop k r 0 h ∈ firstOrderLift I_base ξ) :
    Ideal.Quotient.mk I_base h = -ξ (I_base.toCotangent ⟨g, hg⟩) := by
  let C1 : FlatLiftChain I_base 1 :=
    (FlatLiftChain.base I_base).extend (trivialFirstOrderLift I_base)
      (trivialFirstOrderLift_isFlatLiftStep I_base)
  have hflat : (polyArtinStep k r 0).IsFlatLift I_base ((FlatLiftChain.base I_base).ideal 0)
      (trivialFirstOrderLift I_base) := C1.isFlatLift
  obtain ⟨(f : PolyArtin k r 1), hf, hf0, (h' : MvPolynomial (Fin r) k), heq, hh'⟩ := hmem
  change polyToBase k r 1 f ∈ I_base at hf0
  change polyLiftBase k r 1 g + polyMulTop k r 0 h = f + polyMulTop k r 0 h' at heq
  change Ideal.Quotient.mk I_base h' = -ξ (I_base.toCotangent ⟨polyToBase k r 1 f, hf0⟩) at hh'
  have htop0 : ∀ x : MvPolynomial (Fin r) k,
      polyToBase k r 1 (polyMulTop k r 0 x) = 0 := fun x => by
    rw [← polyToBase_polyArtinProj k r 0, polyArtinProj_polyMulTop, map_zero]
  have hbase_f : polyToBase k r 1 f = g := by
    have h1 := congrArg (polyToBase k r 1) heq
    rw [map_add, polyToBase_polyLiftBase, htop0, add_zero, map_add, htop0, add_zero] at h1
    exact h1.symm
  have hdiff_proj : polyArtinProj k r 0 (polyLiftBase k r 1 g - f) = 0 := by
    apply (polyArtinZeroEquiv k r).injective
    rw [map_zero]
    change polyToBase k r 0 (polyArtinProj k r 0 (polyLiftBase k r 1 g - f)) = 0
    rw [polyToBase_polyArtinProj, map_sub, polyToBase_polyLiftBase, hbase_f, sub_self]
  obtain ⟨u, hu⟩ := (polyArtinProj_eq_zero_iff k r 0 _).mp hdiff_proj
  have hu_mem : u ∈ I_base := by
    have hmul_u : (polyArtinStep k r 0).mulTop u ∈ trivialFirstOrderLift I_base := by
      change polyMulTop k r 0 u ∈ trivialFirstOrderLift I_base
      rw [← hu]
      exact sub_mem (Ideal.mem_map_of_mem _ hg) hf
    exact (hflat.mulTop_mem_iff u).mp hmul_u
  have htop : polyMulTop k r 0 (h - h' + u) = 0 := by
    rw [map_add, map_sub, ← hu]
    linear_combination heq
  have h0 : h - h' + u = 0 := polyMulTop_injective k r 0 (by simpa using htop)
  have hmk : Ideal.Quotient.mk I_base h = Ideal.Quotient.mk I_base h' := by
    rw [Ideal.Quotient.eq]
    have : h - h' = -u := eq_neg_of_add_eq_zero_left h0
    rw [this]
    exact neg_mem hu_mem
  have hsub : (⟨polyToBase k r 1 f, hf0⟩ : I_base) = ⟨g, hg⟩ := Subtype.ext hbase_f
  rw [hmk, hh', hsub]

end AffineDeformation

end TauCeti.AlgebraicGeometry
