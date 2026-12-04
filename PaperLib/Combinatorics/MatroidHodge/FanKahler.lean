module

public import PaperLib.Combinatorics.MatroidHodge.FanBalancing
public import PaperLib.Combinatorics.MatroidHodge.FanProd
public import PaperLib.Combinatorics.MatroidHodge.FanHomotopy
public import PaperLib.Combinatorics.MatroidHodge.FanKunneth
public import PaperLib.Combinatorics.MatroidHodge.KahlerDecomp

/-!
# Kähler Package Induction for Balanced Simplicial Fans

This module establishes the recursive Kähler predicate `SimplicialFan.FullKahler` on balanced
simplicial fans, proves invariance under fan isomorphisms and base cases of dimension `0` and `1`,
establishes Star-HR ⇒ Hard Lefschetz and ample-cone propagation from a single nef class, and
proves closure under Cartesian products (`FullKahler.prod`).
-/

@[expose] public section

open BigOperators Finset GradedAlgebra

/-! ### 3. `FullKahler`, Fan Isomorphisms, and Base Cases (`dim = 0, 1`) -/

namespace SimplicialFan

section FullKahlerDef

/-- Auxiliary dimension-indexed recursion for `SimplicialFan.FullKahler`. -/
def FullKahlerAt : (n : ℕ) → ∀ {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V),
    S.dim = n → S.IsBalanced → Prop
  | 0, _, _, _, S, _, hbal =>
      (∃ h : S.piece 1, S.IsAmple h) ∧
      (∀ h : S.piece 1, S.IsAmple h →
        SatisfiesKahlerPackage S.piece S.dim (S.balancedDeg hbal) h.2)
  | n + 1, _, _, _, S, hdim, hbal =>
      (∃ h : S.piece 1, S.IsAmple h) ∧
      (∀ h : S.piece 1, S.IsAmple h →
        SatisfiesKahlerPackage S.piece S.dim (S.balancedDeg hbal) h.2) ∧
      (∀ v, FullKahlerAt n (S.star v) (by simp [hdim]) (hbal.star v))

/-- A balanced simplicial fan `S` satisfies `FullKahler` if it has a nonempty ample cone, every
ample class satisfies the full Kähler package `(PD, HL, HR)`, and recursively every star
`S.star v` satisfies `FullKahler`. -/
def FullKahler {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V)
    (hbal : S.IsBalanced) : Prop :=
  FullKahlerAt S.dim S rfl hbal

lemma fullKahler_def {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V)
    (hbal : S.IsBalanced) :
    S.FullKahler hbal = FullKahlerAt S.dim S rfl hbal := rfl

/-- Unfolding characterization of `FullKahler`. -/
lemma fullKahler_iff {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {hbal : S.IsBalanced} :
    S.FullKahler hbal ↔
      (∃ h : S.piece 1, S.IsAmple h) ∧
      (∀ h : S.piece 1, S.IsAmple h →
        SatisfiesKahlerPackage S.piece S.dim (S.balancedDeg hbal) h.2) ∧
      (∀ v : V, (S.star v).FullKahler (hbal.star v)) := by
  have haux : ∀ n {W : Type} [Fintype W] [DecidableEq W] (T : SimplicialFan W)
      (hd : T.dim = n) (hb : T.IsBalanced),
      FullKahlerAt n T hd hb ↔
        (∃ h : T.piece 1, T.IsAmple h) ∧
        (∀ h : T.piece 1, T.IsAmple h →
          SatisfiesKahlerPackage T.piece T.dim (T.balancedDeg hb) h.2) ∧
        (∀ v : W, (T.star v).FullKahler (hb.star v)) := by
    intro n W _ _ T hd hb
    cases n with
    | zero =>
      have hempty := isEmpty_of_dim_eq_zero T hd
      simp only [FullKahlerAt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun v ↦ hempty.elim v⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    | succ m =>
      simp only [FullKahlerAt, FullKahler]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
      have hsdim : (T.star v).dim = m := by simp [hd]
      cases hsdim; rfl
  exact haux S.dim S rfl hbal

lemma FullKahler.exists_isAmple {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {hbal : S.IsBalanced} (hFK : S.FullKahler hbal) :
    ∃ h : S.piece 1, S.IsAmple h :=
  (fullKahler_iff.mp hFK).1

lemma FullKahler.kahler {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {hbal : S.IsBalanced} (hFK : S.FullKahler hbal) {h : S.piece 1} (hh : S.IsAmple h) :
    SatisfiesKahlerPackage S.piece S.dim (S.balancedDeg hbal) h.2 :=
  (fullKahler_iff.mp hFK).2.1 h hh

lemma FullKahler.star {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {hbal : S.IsBalanced} (hFK : S.FullKahler hbal) (v : V) :
    (S.star v).FullKahler (hbal.star v) :=
  (fullKahler_iff.mp hFK).2.2 v

lemma FullKahler.poincare {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {hbal : S.IsBalanced} (hFK : S.FullKahler hbal) :
    SatisfiesPoincareDuality S.piece S.dim (S.balancedDeg hbal) := by
  obtain ⟨h, hh⟩ := hFK.exists_isAmple
  exact (hFK.kahler hh).1

/-- Every balanced fan has a nontrivial Chow ring (since `balancedDeg` equals `1` on a maximal
cone monomial). -/
lemma nontrivial_chowRing_of_isBalanced {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} (hbal : S.IsBalanced) : Nontrivial S.ChowRing := by
  obtain ⟨σ, hσ, _, hc⟩ := S.pure S.empty_mem
  have h1 : S.balancedDeg hbal ⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩ = 1 :=
    S.balancedDeg_coneMonomial hbal hσ hc
  refine ⟨⟨S.coneMonomial σ, 0, fun h0 ↦ ?_⟩⟩
  have hsub : (⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩ : S.piece S.dim) = 0 :=
    Subtype.ext h0
  rw [hsub, map_zero] at h1
  norm_num at h1

private lemma satisfiesKahlerPackage_congr_dim {A : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {deg₂ : 𝒜 d₂ →ₗ[ℝ] ℝ} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : SatisfiesKahlerPackage 𝒜 d₁
      (deg₂.comp (LinearEquiv.ofEq _ _ (congrArg 𝒜 hd)).toLinearMap) hℓ) :
    SatisfiesKahlerPackage 𝒜 d₂ deg₂ hℓ := by
  cases hd
  simpa using hKP

/-- Transfer `SatisfiesKahlerPackage` along a `FanIso`. -/
theorem satisfiesKahlerPackage_fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) (hbal₁ : S₁.IsBalanced) (hbal₂ : S₂.IsBalanced)
    {h : S₁.piece 1}
    (hKP : SatisfiesKahlerPackage S₁.piece S₁.dim (S₁.balancedDeg hbal₁) h.2) :
    SatisfiesKahlerPackage S₂.piece S₂.dim (S₂.balancedDeg hbal₂) (e.pieceEquiv 1 h).2 := by
  have hmem : ∀ k x, e.chowEquiv x ∈ S₂.piece k ↔ x ∈ S₁.piece k := fun k x ↦
    ⟨fun hx ↦ by
      have h1 := e.symm.chowEquiv_mem_piece hx
      have h2 : e.symm.chowEquiv (e.chowEquiv x) = x := e.chowEquiv.symm_apply_apply x
      rwa [h2] at h1, fun hx ↦ e.chowEquiv_mem_piece hx⟩
  have hdim := e.dim_eq
  have hdeg : ∀ (x : S₁.piece S₁.dim),
      (S₂.balancedDeg hbal₂) ⟨e.chowEquiv x.1, hdim ▸ (hmem S₁.dim x.1).mpr x.2⟩ =
        S₁.balancedDeg hbal₁ x := fun x ↦ by
    have h1 := balancedDeg_fanIso e hbal₁ hbal₂ x
    convert h1 using 1
  have hKP' : SatisfiesKahlerPackage S₂.piece S₁.dim
      ((S₂.balancedDeg hbal₂).comp
        (LinearEquiv.ofEq _ _ (congrArg S₂.piece hdim)).toLinearMap)
      (e.pieceEquiv 1 h).2 :=
    satisfiesKahlerPackage_of_algEquiv e.chowEquiv hmem (fun x ↦ hdeg x) rfl hKP
  exact satisfiesKahlerPackage_congr_dim S₂.piece hdim hKP'

/-- `FullKahler` is invariant under `FanIso`. -/
theorem FullKahler.fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) {hbal₁ : S₁.IsBalanced} {hbal₂ : S₂.IsBalanced}
    (hFK : S₁.FullKahler hbal₁) :
    S₂.FullKahler hbal₂ := by
  suffices haux : ∀ n {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
      {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂} (f : FanIso T₁ T₂)
      {hb₁ : T₁.IsBalanced} {hb₂ : T₂.IsBalanced},
      T₁.dim = n → T₁.FullKahler hb₁ → T₂.FullKahler hb₂ from
    haux S₁.dim e rfl hFK
  intro n
  induction n with
  | zero =>
    intro W₁ W₂ _ _ _ _ T₁ T₂ f hb₁ hb₂ hd hT₁
    rw [fullKahler_iff]
    obtain ⟨h₁, hh₁⟩ := hT₁.exists_isAmple
    have hempty₂ := isEmpty_of_dim_eq_zero T₂ (f.dim_eq.symm.trans hd)
    refine ⟨⟨f.pieceEquiv 1 h₁, hh₁.fanIso f⟩, fun h₂ hh₂ ↦ ?_, fun v ↦ hempty₂.elim v⟩
    have h1 := satisfiesKahlerPackage_fanIso f hb₁ hb₂ (hT₁.kahler (hh₂.fanIso f.symm))
    have heq : f.pieceEquiv 1 (f.symm.pieceEquiv 1 h₂) = h₂ :=
      Subtype.ext (f.chowEquiv.apply_symm_apply h₂.1)
    rwa [heq] at h1
  | succ m ih =>
    intro W₁ W₂ _ _ _ _ T₁ T₂ f hb₁ hb₂ hd hT₁
    rw [fullKahler_iff]
    obtain ⟨h₁, hh₁⟩ := hT₁.exists_isAmple
    refine ⟨⟨f.pieceEquiv 1 h₁, hh₁.fanIso f⟩, fun h₂ hh₂ ↦ ?_, fun v₂ ↦ ?_⟩
    · have h1 := satisfiesKahlerPackage_fanIso f hb₁ hb₂ (hT₁.kahler (hh₂.fanIso f.symm))
      have heq : f.pieceEquiv 1 (f.symm.pieceEquiv 1 h₂) = h₂ :=
        Subtype.ext (f.chowEquiv.apply_symm_apply h₂.1)
      rwa [heq] at h1
    · obtain ⟨v₁, rfl⟩ := f.toEquiv.surjective v₂
      exact ih (f.star v₁) (hb₂ := hb₂.star (f.toEquiv v₁)) (by simp [hd]) (hT₁.star v₁)

/-- Every 0-dimensional balanced simplicial fan satisfies `FullKahler`. -/
theorem fullKahler_of_dim_zero {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} (hbal : S.IsBalanced) (h0 : S.dim = 0) :
    S.FullKahler hbal := by
  have hempty := isEmpty_of_dim_eq_zero S h0
  have hone_ne : (1 : S.ChowRing) ≠ 0 := by
    have h1 : S.balancedDeg hbal
        ⟨1, h0 ▸ (SetLike.GradedOne.one_mem : (1 : S.ChowRing) ∈ S.piece 0)⟩ = 1 := by
      have hc := S.balancedDeg_coneMonomial hbal S.empty_mem (by simp [h0])
      convert hc using 2; apply Subtype.ext; simp [coneMonomial_def]
    intro hzero
    have hsub : (⟨1, h0 ▸ (SetLike.GradedOne.one_mem : (1 : S.ChowRing) ∈ S.piece 0)⟩ :
        S.piece S.dim) = 0 := Subtype.ext hzero
    rw [hsub, map_zero] at h1; norm_num at h1
  have hdeg_smul : ∀ (a : ℝ),
      S.balancedDeg hbal ⟨a • (1 : S.ChowRing),
        h0 ▸ (S.piece 0).smul_mem a SetLike.GradedOne.one_mem⟩ = a := fun a ↦ by
    have hc := S.balancedDeg_coneMonomial hbal S.empty_mem (by simp [h0])
    have h1 : S.balancedDeg hbal ⟨1, h0 ▸ SetLike.GradedOne.one_mem⟩ = 1 := by
      convert hc using 2; apply Subtype.ext; simp [coneMonomial_def]
    have hsub : (⟨a • (1 : S.ChowRing),
        h0 ▸ (S.piece 0).smul_mem a SetLike.GradedOne.one_mem⟩ : S.piece S.dim) =
        a • ⟨1, h0 ▸ SetLike.GradedOne.one_mem⟩ := rfl
    rw [hsub, map_smul, h1, smul_eq_mul, mul_one]
  have hzero_span : ∀ x : S.piece 0, ∃ a : ℝ, x.1 = a • (1 : S.ChowRing) := by
    rintro ⟨x, hx⟩
    rw [S.piece_zero_eq_span_one, Submodule.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx; exact ⟨a, ha.symm⟩
  rw [fullKahler_iff]
  refine ⟨⟨0, fun _ _ ↦ ⟨0, by simp, fun v _ ↦ hempty.elim v, fun v _ _ ↦ hempty.elim v⟩⟩,
    fun h _ ↦ ?_, fun v ↦ hempty.elim v⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesPoincareDuality_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hone_mem : (1 : S.ChowRing) ∈ S.piece (S.dim - 0) := by
      rw [h0, Nat.sub_zero]; exact (SetLike.GradedOne.one_mem : (1 : S.ChowRing) ∈ S.piece 0)
    constructor
    · intro x₁ x₂ hEq
      obtain ⟨a₁, ha₁⟩ := hzero_span x₁
      obtain ⟨a₂, ha₂⟩ := hzero_span x₂
      have h1 := LinearMap.congr_fun hEq ⟨1, hone_mem⟩
      simp only [poincarePairing_apply] at h1
      have hL : S.balancedDeg hbal ⟨x₁.1 * 1,
          mul_mem_top_of_le S.piece S.dim hk x₁.2 hone_mem⟩ = a₁ := by
        rw [← hdeg_smul a₁]; congr 1; apply Subtype.ext; simp [ha₁]
      have hR : S.balancedDeg hbal ⟨x₂.1 * 1,
          mul_mem_top_of_le S.piece S.dim hk x₂.2 hone_mem⟩ = a₂ := by
        rw [← hdeg_smul a₂]; congr 1; apply Subtype.ext; simp [ha₂]
      rw [hL, hR] at h1
      exact Subtype.ext (by rw [ha₁, ha₂, h1])
    · intro φ
      let c : ℝ := φ ⟨1, hone_mem⟩
      refine ⟨⟨c • 1, (S.piece 0).smul_mem c SetLike.GradedOne.one_mem⟩, ?_⟩
      ext y
      obtain ⟨b, hb⟩ := hzero_span ⟨y.1, by simpa [h0] using y.2⟩
      simp only [poincarePairing_apply]
      have hL : S.balancedDeg hbal ⟨(c • (1 : S.ChowRing)) * y.1,
          mul_mem_top_of_le S.piece S.dim hk
            ((S.piece 0).smul_mem c SetLike.GradedOne.one_mem) y.2⟩ = c * b := by
        rw [← hdeg_smul (c * b)]; congr 1; apply Subtype.ext
        dsimp only; rw [hb, smul_mul_smul, one_mul]
      have hR : φ y = b * c := by
        have hy : y = b • ⟨1, hone_mem⟩ := Subtype.ext (by simpa using hb)
        rw [hy, map_smul, smul_eq_mul]
      rw [hL, hR, mul_comm]
  · rw [satisfiesHardLefschetz_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    constructor
    · intro x₁ x₂ hEq
      have h1 := congrArg Subtype.val hEq
      simpa [coe_lefschetzMap_apply, h0] using h1
    · intro y
      refine ⟨⟨y.1, by simpa [h0] using y.2⟩, Subtype.ext ?_⟩
      simp [coe_lefschetzMap_apply, h0]
  · rw [satisfiesHodgeRiemann_iff]
    intro k hk x _ hxne
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨a, ha⟩ := hzero_span x
    have hane : a ≠ 0 := fun h ↦ hxne (Subtype.ext (by simp [ha, h]))
    have hval : lefschetzBilin S.piece S.dim (S.balancedDeg hbal) h.2 0 hk x x = a * a := by
      simp only [lefschetzBilin_apply]
      rw [← hdeg_smul (a * a)]; congr 1; apply Subtype.ext
      dsimp only
      rw [h0, Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, ha, smul_mul_smul, one_mul]
    rw [hval, pow_zero, one_mul]
    exact mul_self_pos.mpr hane

/-- `pointFan` satisfies `FullKahler`. -/
theorem fullKahler_pointFan : pointFan.FullKahler isBalanced_pointFan :=
  fullKahler_of_dim_zero isBalanced_pointFan rfl

/-- Every balanced 1-dimensional simplicial fan in which all rays define the same divisor class
satisfies `FullKahler` (covering both `projLineFan` and every rank-2 Bergman fan). -/
theorem fullKahler_of_dim_one {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} (hbal : S.IsBalanced) (h1 : S.dim = 1)
    (hray : ∀ u v : V, S.rayClass u = S.rayClass v) :
    S.FullKahler hbal := by
  obtain ⟨σ₀, hσ₀, _, hc₀⟩ := S.pure S.empty_mem
  rw [h1] at hc₀
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc₀
  have hdeg_v0 : S.balancedDeg hbal ⟨S.rayClass v₀, h1 ▸ S.rayClass_mem_one v₀⟩ = 1 := by
    have hc := S.balancedDeg_coneMonomial hbal hσ₀ (by omega)
    convert hc using 2; apply Subtype.ext
    dsimp only; rw [hv₀, coneMonomial_def, Finset.prod_singleton]
  have hspan0 : ∀ x : S.piece 0, ∃ a : ℝ, x.1 = a • (1 : S.ChowRing) := by
    rintro ⟨x, hx⟩
    rw [S.piece_zero_eq_span_one, Submodule.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx; exact ⟨a, ha.symm⟩
  have hspan1 : ∀ y : S.piece 1, ∃ a : ℝ, y.1 = a • S.rayClass v₀ := by
    rintro ⟨y, hy⟩
    dsimp only
    rw [S.piece_eq_span_coneMonomial 1] at hy
    refine Submodule.span_induction (fun z hz ↦ ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, add_smul]⟩)
      (fun r _ _ ⟨a, ha⟩ ↦ ⟨r * a, by rw [ha, mul_smul]⟩) hy
    obtain ⟨σ, _, hcard, rfl⟩ := hz
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨1, ?_⟩
    rw [one_smul, coneMonomial_def, Finset.prod_singleton, hray u v₀]
  have hdeg_smul : ∀ a : ℝ,
      S.balancedDeg hbal ⟨a • S.rayClass v₀,
        h1 ▸ (S.piece 1).smul_mem a (S.rayClass_mem_one v₀)⟩ = a := fun a ↦ by
    have hsub : (⟨a • S.rayClass v₀,
        h1 ▸ (S.piece 1).smul_mem a (S.rayClass_mem_one v₀)⟩ : S.piece S.dim) =
        a • ⟨S.rayClass v₀, h1 ▸ S.rayClass_mem_one v₀⟩ := rfl
    rw [hsub, map_smul, hdeg_v0, smul_eq_mul, mul_one]
  have htwo : ∀ u : V, ∃ w : V, w ≠ u := fun u ↦ by
    obtain ⟨f, hf, hfeq⟩ := S.simplicial (S.singleton_mem u) (fun _ ↦ 1)
    have hfu : f u = 1 := hfeq u (Finset.mem_singleton_self u)
    have hsum0 : ∑ v : V, f v = 0 := by
      have hb := hbal ∅ S.empty_mem (by simp [h1]) f hf (fun _ h ↦ absurd h (Finset.notMem_empty _))
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∉ (∅ : Finset V) ∧
          insert v ∅ ∈ S.cones) = Finset.univ := by
        ext v; simp [S.singleton_mem v]
      rwa [hfilt] at hb
    by_contra hall
    push Not at hall
    have huniq : Finset.univ = ({u} : Finset V) := by
      ext v; simp [hall v]
    rw [huniq, Finset.sum_singleton, hfu] at hsum0
    norm_num at hsum0
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  have hample_v0 : S.IsAmple ⟨S.rayClass v₀, S.rayClass_mem_one v₀⟩ := by
    intro τ hτ
    have hle := S.card_le_dim hτ
    rw [h1] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hc0 | hc1
    · have hτe : τ = ∅ := Finset.card_eq_zero.mp hc0
      subst hτe
      refine ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, ?_, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ _ _ ↦ inv_pos.mpr hcard_pos⟩
      have hsum : (∑ v : V, (Fintype.card V : ℝ)⁻¹ • S.rayClass v) =
          ∑ _v : V, (Fintype.card V : ℝ)⁻¹ • S.rayClass v₀ :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hray v v₀]
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hcard_pos), one_smul]
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨w, hwu⟩ := htwo u
      refine ⟨fun v ↦ if v = w then 1 else 0, ?_, fun v hv ↦ ?_, fun v hv hi ↦ ?_⟩
      · simp [hray w v₀]
      · rw [Finset.mem_singleton.mp hv]; simp [hwu.symm]
      · have hgt := S.card_le_dim hi
        rw [Finset.card_insert_of_notMem hv, Finset.card_singleton, h1] at hgt
        omega
  rw [fullKahler_iff]
  refine ⟨⟨⟨S.rayClass v₀, S.rayClass_mem_one v₀⟩, hample_v0⟩, fun h hh ↦ ?_,
    fun v ↦ fullKahler_of_dim_zero (hbal.star v) (by simp [h1])⟩
  obtain ⟨c, hc_eq, hc_pos⟩ := hh.exists_pos_rayClass_sum
  have hsum_pos : 0 < ∑ v : V, c v :=
    Finset.sum_pos (fun v _ ↦ hc_pos v) ⟨v₀, Finset.mem_univ v₀⟩
  have hh_eq : h.1 = (∑ v : V, c v) • S.rayClass v₀ := by
    rw [hc_eq, Finset.sum_smul]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hray v v₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesPoincareDuality_iff]
    intro k hk
    have hk_le : k ≤ S.dim := hk
    rw [h1] at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have hv0_mem : S.rayClass v₀ ∈ S.piece (S.dim - 0) := by
        rw [h1, Nat.sub_zero]; exact S.rayClass_mem_one v₀
      constructor
      · intro x₁ x₂ hEq
        obtain ⟨a₁, ha₁⟩ := hspan0 x₁
        obtain ⟨a₂, ha₂⟩ := hspan0 x₂
        have hy := LinearMap.congr_fun hEq ⟨S.rayClass v₀, hv0_mem⟩
        simp only [poincarePairing_apply] at hy
        have hL : S.balancedDeg hbal ⟨x₁.1 * S.rayClass v₀,
            mul_mem_top_of_le S.piece S.dim hk_le x₁.2 hv0_mem⟩ = a₁ := by
          rw [← hdeg_smul a₁]; congr 1; apply Subtype.ext
          dsimp only; rw [ha₁, smul_mul_assoc, one_mul]
        have hR : S.balancedDeg hbal ⟨x₂.1 * S.rayClass v₀,
            mul_mem_top_of_le S.piece S.dim hk_le x₂.2 hv0_mem⟩ = a₂ := by
          rw [← hdeg_smul a₂]; congr 1; apply Subtype.ext
          dsimp only; rw [ha₂, smul_mul_assoc, one_mul]
        rw [hL, hR] at hy
        exact Subtype.ext (by rw [ha₁, ha₂, hy])
      · intro φ
        let a : ℝ := φ ⟨S.rayClass v₀, hv0_mem⟩
        refine ⟨⟨a • 1, (S.piece 0).smul_mem a SetLike.GradedOne.one_mem⟩, ?_⟩
        ext y
        obtain ⟨b, hb⟩ := hspan1 ⟨y.1, by simpa [h1] using y.2⟩
        simp only [poincarePairing_apply]
        have hL : S.balancedDeg hbal ⟨(a • (1 : S.ChowRing)) * y.1,
            mul_mem_top_of_le S.piece S.dim hk_le
              ((S.piece 0).smul_mem a SetLike.GradedOne.one_mem) y.2⟩ = a * b := by
          rw [← hdeg_smul (a * b)]; congr 1; apply Subtype.ext
          dsimp only; rw [hb, smul_mul_smul, one_mul]
        have hR : φ y = b * a := by
          have hy : y = b • ⟨S.rayClass v₀, hv0_mem⟩ := Subtype.ext (by simpa using hb)
          rw [hy, map_smul, smul_eq_mul]
        rw [hL, hR, mul_comm]
    · have hone_mem : (1 : S.ChowRing) ∈ S.piece (S.dim - 1) := by
        rw [h1, Nat.sub_self]; exact (SetLike.GradedOne.one_mem : (1 : S.ChowRing) ∈ S.piece 0)
      constructor
      · intro x₁ x₂ hEq
        obtain ⟨a₁, ha₁⟩ := hspan1 x₁
        obtain ⟨a₂, ha₂⟩ := hspan1 x₂
        have hy := LinearMap.congr_fun hEq ⟨1, hone_mem⟩
        simp only [poincarePairing_apply] at hy
        have hL : S.balancedDeg hbal ⟨x₁.1 * 1,
            mul_mem_top_of_le S.piece S.dim hk_le x₁.2 hone_mem⟩ = a₁ := by
          rw [← hdeg_smul a₁]; congr 1; apply Subtype.ext; simp [ha₁]
        have hR : S.balancedDeg hbal ⟨x₂.1 * 1,
            mul_mem_top_of_le S.piece S.dim hk_le x₂.2 hone_mem⟩ = a₂ := by
          rw [← hdeg_smul a₂]; congr 1; apply Subtype.ext; simp [ha₂]
        rw [hL, hR] at hy
        exact Subtype.ext (by rw [ha₁, ha₂, hy])
      · intro φ
        let a : ℝ := φ ⟨1, hone_mem⟩
        refine ⟨⟨a • S.rayClass v₀, (S.piece 1).smul_mem a (S.rayClass_mem_one v₀)⟩, ?_⟩
        ext y
        obtain ⟨b, hb⟩ := hspan0 ⟨y.1, by simpa [h1] using y.2⟩
        simp only [poincarePairing_apply]
        have hL : S.balancedDeg hbal ⟨(a • S.rayClass v₀) * y.1,
            mul_mem_top_of_le S.piece S.dim hk_le
              ((S.piece 1).smul_mem a (S.rayClass_mem_one v₀)) y.2⟩ = a * b := by
          rw [← hdeg_smul (a * b)]; congr 1; apply Subtype.ext
          dsimp only; rw [hb, smul_mul_smul, mul_one]
        have hR : φ y = b * a := by
          have hy : y = b • ⟨1, hone_mem⟩ := Subtype.ext (by simpa using hb)
          rw [hy, map_smul, smul_eq_mul]
        rw [hL, hR, mul_comm]
  · rw [satisfiesHardLefschetz_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hmul_mem : ∀ z : S.piece 0, h.1 * z.1 ∈ S.piece S.dim := fun z ↦ by
      have hm := SetLike.GradedMul.mul_mem h.2 z.2
      rwa [show 1 + 0 = S.dim by omega] at hm
    constructor
    · intro x₁ x₂ hEq
      obtain ⟨a₁, ha₁⟩ := hspan0 x₁
      obtain ⟨a₂, ha₂⟩ := hspan0 x₂
      have hsub : S.balancedDeg hbal ⟨h.1 * x₁.1, hmul_mem x₁⟩ =
          S.balancedDeg hbal ⟨h.1 * x₂.1, hmul_mem x₂⟩ := by
        congr 1; apply Subtype.ext
        have := congrArg Subtype.val hEq
        simpa [coe_lefschetzMap_apply, h1] using this
      have hL : S.balancedDeg hbal ⟨h.1 * x₁.1, hmul_mem x₁⟩ =
          (∑ v : V, c v) * a₁ := by
        rw [← hdeg_smul ((∑ v : V, c v) * a₁)]; congr 1; apply Subtype.ext
        dsimp only; rw [hh_eq, ha₁, smul_mul_smul, mul_one]
      have hR : S.balancedDeg hbal ⟨h.1 * x₂.1, hmul_mem x₂⟩ =
          (∑ v : V, c v) * a₂ := by
        rw [← hdeg_smul ((∑ v : V, c v) * a₂)]; congr 1; apply Subtype.ext
        dsimp only; rw [hh_eq, ha₂, smul_mul_smul, mul_one]
      rw [hL, hR] at hsub
      have haeq : a₁ = a₂ := mul_left_cancel₀ (ne_of_gt hsum_pos) hsub
      exact Subtype.ext (by rw [ha₁, ha₂, haeq])
    · intro y
      obtain ⟨b, hb⟩ := hspan1 ⟨y.1, by simpa [h1] using y.2⟩
      refine ⟨⟨(b / ∑ v : V, c v) • 1, (S.piece 0).smul_mem _ SetLike.GradedOne.one_mem⟩,
        Subtype.ext ?_⟩
      simp only [coe_lefschetzMap_apply, h1, Nat.mul_zero, Nat.sub_zero, pow_one, hh_eq,
        smul_mul_smul, mul_one, mul_div_cancel₀ _ (ne_of_gt hsum_pos)]
      exact hb.symm
  · rw [satisfiesHodgeRiemann_iff]
    intro k hk x _ hxne
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨a, ha⟩ := hspan0 x
    have hane : a ≠ 0 := fun h0 ↦ hxne (Subtype.ext (by simp [ha, h0]))
    have hval : lefschetzBilin S.piece S.dim (S.balancedDeg hbal) h.2 0 hk x x =
        (∑ v : V, c v) * (a * a) := by
      simp only [lefschetzBilin_apply]
      rw [← hdeg_smul ((∑ v : V, c v) * (a * a))]; congr 1; apply Subtype.ext
      dsimp only
      rw [h1, Nat.mul_zero, Nat.sub_zero, pow_one, hh_eq, ha, smul_mul_smul, one_mul,
        smul_mul_smul, mul_one]
    rw [hval, pow_zero, one_mul]
    exact mul_pos hsum_pos (mul_self_pos.mpr hane)

/-- `projLineFan` satisfies `FullKahler`. -/
theorem fullKahler_projLineFan : projLineFan.FullKahler isBalanced_projLineFan :=
  fullKahler_of_dim_one isBalanced_projLineFan projLineFan_dim fun u v ↦ by
    cases u <;> cases v <;> simp [projLineFan_rayClass_false_eq_true]

end FullKahlerDef

/-! ### 4. Star-HR ⇒ Hard Lefschetz & Ample-Cone Propagation -/

section StarPropagation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- If `x ∈ S.piece k` with `k < S.dim` pulls back to `0` on every star `S.star v` and `S`
satisfies Poincaré duality, then `x = 0`. -/
lemma eq_zero_of_starPull_eq_zero {S : SimplicialFan V} (hbal : S.IsBalanced)
    (hPD : SatisfiesPoincareDuality S.piece S.dim (S.balancedDeg hbal))
    {k : ℕ} (hk : k < S.dim) {x : S.piece k} (hstar : ∀ v : V, S.starPull v x.1 = 0) :
    x = 0 := by
  let M : Submodule ℝ S.ChowRing :=
    { carrier := { z | ∃ hz : z ∈ S.piece (S.dim - k),
        S.balancedDeg hbal ⟨x.1 * z, mul_mem_top_of_le S.piece S.dim hk.le x.2 hz⟩ = 0 }
      zero_mem' := ⟨(S.piece (S.dim - k)).zero_mem, by
        have h0 : (⟨x.1 * 0, mul_mem_top_of_le S.piece S.dim hk.le x.2
            (S.piece (S.dim - k)).zero_mem⟩ : S.piece S.dim) = 0 := Subtype.ext (mul_zero _)
        rw [h0, map_zero]⟩
      add_mem' := by
        rintro u w ⟨hu, hdu⟩ ⟨hw, hdw⟩
        refine ⟨(S.piece (S.dim - k)).add_mem hu hw, ?_⟩
        have hsum : (⟨x.1 * (u + w), mul_mem_top_of_le S.piece S.dim hk.le x.2
              ((S.piece (S.dim - k)).add_mem hu hw)⟩ : S.piece S.dim) =
            ⟨x.1 * u, mul_mem_top_of_le S.piece S.dim hk.le x.2 hu⟩ +
            ⟨x.1 * w, mul_mem_top_of_le S.piece S.dim hk.le x.2 hw⟩ := Subtype.ext (mul_add _ _ _)
        rw [hsum, map_add, hdu, hdw, add_zero]
      smul_mem' := by
        rintro r u ⟨hu, hdu⟩
        refine ⟨(S.piece (S.dim - k)).smul_mem r hu, ?_⟩
        have hsm : (⟨x.1 * (r • u), mul_mem_top_of_le S.piece S.dim hk.le x.2
              ((S.piece (S.dim - k)).smul_mem r hu)⟩ : S.piece S.dim) =
            r • ⟨x.1 * u, mul_mem_top_of_le S.piece S.dim hk.le x.2 hu⟩ :=
          Subtype.ext (mul_smul_comm _ _ _)
        rw [hsm, map_smul, hdu, smul_zero] }
  have hle : S.piece (S.dim - k) ≤ M := by
    rw [S.piece_eq_span_coneMonomial (S.dim - k), Submodule.span_le]
    rintro _ ⟨σ, _, hcard, rfl⟩
    refine ⟨hcard ▸ S.coneMonomial_mem_piece σ, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < σ.card by omega)
    have hσ : σ = insert v (σ.erase v) := (Finset.insert_erase hv).symm
    have hmon : S.coneMonomial σ = S.rayClass v * S.coneMonomial (σ.erase v) := by
      conv_lhs => rw [hσ]
      rw [coneMonomial_def, Finset.prod_insert (Finset.notMem_erase v σ), ← coneMonomial_def]
    have hrem : x.1 * S.coneMonomial (σ.erase v) ∈ S.piece (S.dim - 1) := by
      have h1 := SetLike.GradedMul.mul_mem x.2 (S.coneMonomial_mem_piece (σ.erase v))
      have hce : (σ.erase v).card = S.dim - k - 1 := by
        rw [Finset.card_erase_of_mem hv, hcard]
      rwa [show k + (σ.erase v).card = S.dim - 1 by omega] at h1
    have hsub : (⟨x.1 * S.coneMonomial σ,
          mul_mem_top_of_le S.piece S.dim hk.le x.2 (hcard ▸ S.coneMonomial_mem_piece σ)⟩ :
        S.piece S.dim) =
        ⟨S.rayClass v * (⟨x.1 * S.coneMonomial (σ.erase v), hrem⟩ : S.piece (S.dim - 1)).1, by
          have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) hrem
          rwa [Nat.add_sub_of_le (by omega)] at h1⟩ :=
      Subtype.ext (by dsimp only; rw [hmon]; ring)
    rw [hsub, S.balancedDeg_rayClass_mul hbal v ⟨x.1 * S.coneMonomial (σ.erase v), hrem⟩]
    have hz' : (⟨S.starPull v (x.1 * S.coneMonomial (σ.erase v)),
        S.starPull_mem_piece v ((S.star_dim v).symm ▸ hrem)⟩ :
        (S.star v).piece (S.star v).dim) = 0 :=
      Subtype.ext (by dsimp only; rw [map_mul, hstar v, zero_mul]; rfl)
    rw [hz', map_zero]
  have h0 : poincarePairing S.piece S.dim (S.balancedDeg hbal) k hk.le x = 0 := by
    ext y
    obtain ⟨_, hdy⟩ := hle y.2
    exact hdy
  exact (hPD k hk.le).1 (by rw [h0, map_zero])

/-- **Star-HR ⇒ Hard Lefschetz**: if a balanced simplicial fan `S` satisfies Poincaré duality and
every star `S.star v` satisfies `FullKahler`, then every ample class on `S` satisfies Hard
Lefschetz. -/
theorem satisfiesHardLefschetz_of_pd_starFullKahler {S : SimplicialFan V} (hbal : S.IsBalanced)
    (hPD : SatisfiesPoincareDuality S.piece S.dim (S.balancedDeg hbal))
    (hstar : ∀ v : V, (S.star v).FullKahler (hbal.star v))
    {h : S.piece 1} (hh : S.IsAmple h) :
    SatisfiesHardLefschetz S.piece S.dim h.2 := by
  rw [satisfiesHardLefschetz_iff]
  intro k hk
  have hfin : Module.finrank ℝ (S.piece k) = Module.finrank ℝ (S.piece (S.dim - k)) :=
    finrank_eq_finrank_sub_of_satisfiesPoincareDuality S.piece S.dim hPD k (by omega)
  suffices hinj : Function.Injective (lefschetzMap S.piece S.dim h.2 k hk) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_cases heq : 2 * k = S.dim
  · have hval := congrArg Subtype.val hx
    simp only [coe_lefschetzMap_apply, Submodule.coe_zero, show S.dim - 2 * k = 0 by omega,
      pow_zero, one_mul] at hval
    exact Subtype.ext hval
  · have hlt : 2 * k < S.dim := lt_of_le_of_ne hk heq
    have hx_eq : h.1 ^ (S.dim - 2 * k) * x.1 = 0 := by
      have := congrArg Subtype.val hx
      simpa [coe_lefschetzMap_apply] using this
    obtain ⟨c, hc_eq, hc_pos⟩ := hh.exists_pos_rayClass_sum
    have hrem_mem : h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1) ∈ S.piece (S.dim - 1) := by
      have h1 := SetLike.GradedMul.mul_mem
        (pow_mem_of_mem_one S.piece h.2 (S.dim - 2 * k - 1))
        (SetLike.GradedMul.mul_mem x.2 x.2)
      rwa [show S.dim - 2 * k - 1 + (k + k) = S.dim - 1 by omega] at h1
    have hsum_zero : ∑ v : V, c v * ((-1 : ℝ) ^ k *
        lefschetzBilin (S.star v).piece (S.star v).dim ((S.star v).balancedDeg (hbal.star v))
          (S.starPullPiece v 1 h).2 k (by simp; omega)
          (S.starPullPiece v k x) (S.starPullPiece v k x)) = 0 := by
      have htop_zero : S.balancedDeg hbal
          ⟨h.1 * (h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1)), by
            have h1 := SetLike.GradedMul.mul_mem h.2 hrem_mem
            rwa [Nat.add_sub_of_le (by omega)] at h1⟩ = 0 := by
        have hz : (⟨h.1 * (h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1)), by
              have h1 := SetLike.GradedMul.mul_mem h.2 hrem_mem
              rwa [Nat.add_sub_of_le (by omega)] at h1⟩ : S.piece S.dim) = 0 := by
          apply Subtype.ext
          have hpow : h.1 * h.1 ^ (S.dim - 2 * k - 1) = h.1 ^ (S.dim - 2 * k) := by
            rw [← pow_succ', show S.dim - 2 * k - 1 + 1 = S.dim - 2 * k by omega]
          calc h.1 * (h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1))
              = (h.1 * h.1 ^ (S.dim - 2 * k - 1)) * x.1 * x.1 := by ring
            _ = (h.1 ^ (S.dim - 2 * k) * x.1) * x.1 := by rw [hpow]
            _ = 0 := by rw [hx_eq, zero_mul]
        rw [hz, map_zero]
      have hdecomp : S.balancedDeg hbal
          ⟨h.1 * (h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1)), by
            have h1 := SetLike.GradedMul.mul_mem h.2 hrem_mem
            rwa [Nat.add_sub_of_le (by omega)] at h1⟩ =
          ∑ v : V, c v * lefschetzBilin (S.star v).piece (S.star v).dim
            ((S.star v).balancedDeg (hbal.star v)) (S.starPullPiece v 1 h).2 k (by simp; omega)
            (S.starPullPiece v k x) (S.starPullPiece v k x) := by
        have hsub : (⟨h.1 * (h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1)), by
              have h1 := SetLike.GradedMul.mul_mem h.2 hrem_mem
              rwa [Nat.add_sub_of_le (by omega)] at h1⟩ : S.piece S.dim) =
            ∑ v : V, c v • ⟨S.rayClass v * (h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1)), by
              have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) hrem_mem
              rwa [Nat.add_sub_of_le (by omega)] at h1⟩ := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, SetLike.val_smul]
          conv_lhs => arg 1; rw [hc_eq]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_mul_assoc]
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_smul, smul_eq_mul,
          S.balancedDeg_rayClass_mul hbal v ⟨h.1 ^ (S.dim - 2 * k - 1) * (x.1 * x.1), hrem_mem⟩]
        congr 1
        simp only [lefschetzBilin_apply]
        congr 1; apply Subtype.ext
        have hexp : (S.star v).dim - 2 * k = S.dim - 2 * k - 1 := by simp; omega
        simp only [coe_starPullPiece_apply, map_mul, map_pow, hexp]
      rw [hdecomp] at htop_zero
      have hfactor : ∑ v : V, c v * ((-1 : ℝ) ^ k *
          lefschetzBilin (S.star v).piece (S.star v).dim ((S.star v).balancedDeg (hbal.star v))
            (S.starPullPiece v 1 h).2 k (by simp; omega)
            (S.starPullPiece v k x) (S.starPullPiece v k x)) =
          (-1 : ℝ) ^ k * ∑ v : V, c v *
            lefschetzBilin (S.star v).piece (S.star v).dim ((S.star v).balancedDeg (hbal.star v))
              (S.starPullPiece v 1 h).2 k (by simp; omega)
              (S.starPullPiece v k x) (S.starPullPiece v k x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hfactor, htop_zero, mul_zero]
    have hprim_v : ∀ v : V,
        S.starPullPiece v k x ∈ kahlerPrimitive (S.star v).piece (S.star v).dim
          (S.starPullPiece v 1 h).1 k := fun v ↦ by
      rw [mem_kahlerPrimitive_iff]
      have hexp : (S.star v).dim - 2 * k + 1 = S.dim - 2 * k := by simp; omega
      change (S.starPull v h.1) ^ ((S.star v).dim - 2 * k + 1) * S.starPull v x.1 = 0
      rw [hexp, ← map_pow, ← map_mul, hx_eq, map_zero]
    have hnn_v : ∀ v : V, 0 ≤ c v * ((-1 : ℝ) ^ k *
        lefschetzBilin (S.star v).piece (S.star v).dim ((S.star v).balancedDeg (hbal.star v))
          (S.starPullPiece v 1 h).2 k (by simp; omega)
          (S.starPullPiece v k x) (S.starPullPiece v k x)) := fun v ↦ by
      by_cases hxv : S.starPullPiece v k x = 0
      · rw [hxv]; simp
      · have hpos := ((hstar v).kahler (hh.starPull v)).2.2 k (by simp; omega)
          (S.starPullPiece v k x) (hprim_v v) hxv
        exact mul_nonneg (hc_pos v).le hpos.le
    have hstar_zero : ∀ v : V, S.starPull v x.1 = 0 := fun v ↦ by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hnn_v w)).mp hsum_zero v
        (Finset.mem_univ v)
      have hterm0 : (-1 : ℝ) ^ k *
          lefschetzBilin (S.star v).piece (S.star v).dim ((S.star v).balancedDeg (hbal.star v))
            (S.starPullPiece v 1 h).2 k (by simp; omega)
            (S.starPullPiece v k x) (S.starPullPiece v k x) = 0 :=
        (mul_eq_zero.mp hall0).resolve_left (ne_of_gt (hc_pos v))
      by_contra hne
      have hxv : S.starPullPiece v k x ≠ 0 := fun h0 ↦ hne (congrArg Subtype.val h0)
      have hpos := ((hstar v).kahler (hh.starPull v)).2.2 k (by simp; omega)
        (S.starPullPiece v k x) (hprim_v v) hxv
      linarith
    exact eq_zero_of_starPull_eq_zero hbal hPD (by omega) hstar_zero

/-- **Ample-Cone Propagation**: if `S` is balanced, all its stars satisfy `FullKahler`, `S` has
an ample class, and there exists at least one nef class `ℓ₀` on `S` satisfying the Kähler
package, then `S` satisfies `FullKahler`. -/
theorem fullKahler_of_star_one_nef {S : SimplicialFan V} (hbal : S.IsBalanced)
    (hstar : ∀ v : V, (S.star v).FullKahler (hbal.star v))
    (hamp : ∃ h : S.piece 1, S.IsAmple h)
    {ℓ₀ : S.piece 1} (hℓ₀_nef : S.IsNef ℓ₀)
    (hKP₀ : SatisfiesKahlerPackage S.piece S.dim (S.balancedDeg hbal) ℓ₀.2) :
    S.FullKahler hbal := by
  rw [fullKahler_iff]
  refine ⟨hamp, fun h hh ↦ ?_, hstar⟩
  refine satisfiesKahlerPackage_of_segment_hl S.piece S.dim
    (S.piece_eq_bot_of_gt (Nat.lt_succ_self S.dim)) hKP₀ fun t ht ↦ ?_
  by_cases ht0 : t = 0
  · subst ht0
    have hHL₀ := hKP₀.2.1
    rw [satisfiesHardLefschetz_iff] at hHL₀ ⊢
    intro k hk
    have hEq : lefschetzMap S.piece S.dim
        ((S.piece 1).add_mem ((S.piece 1).smul_mem (1 - (0 : ℝ)) ℓ₀.2)
          ((S.piece 1).smul_mem (0 : ℝ) h.2)) k hk =
        lefschetzMap S.piece S.dim ℓ₀.2 k hk := by
      ext x; simp
    rw [hEq]; exact hHL₀ k hk
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    let h_t : S.piece 1 := (1 - t) • ℓ₀ + t • h
    have hh_t : S.IsAmple h_t := (hℓ₀_nef.smul_of_nonneg h1t_nn).add_isAmple (hh.smul_of_pos ht_pos)
    exact satisfiesHardLefschetz_of_pd_starFullKahler hbal hKP₀.1 hstar hh_t

end StarPropagation

/-! ### 5. Closure under Products, `ℙ¹`-Bundles, and 2-Cone Subdivisions -/

section ClosureTheorems

/-- **Product Closure**: if `S₁` and `S₂` satisfy `FullKahler`, then `S₁.prod S₂` satisfies
`FullKahler`. -/
theorem FullKahler.prod {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {hbal₁ : S₁.IsBalanced} {hbal₂ : S₂.IsBalanced}
    (hFK₁ : S₁.FullKahler hbal₁) (hFK₂ : S₂.FullKahler hbal₂) :
    (S₁.prod S₂).FullKahler (hbal₁.prod hbal₂) := by
  suffices haux : ∀ n {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
      {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
      {hb₁ : T₁.IsBalanced} {hb₂ : T₂.IsBalanced},
      T₁.dim + T₂.dim = n → T₁.FullKahler hb₁ → T₂.FullKahler hb₂ →
        (T₁.prod T₂).FullKahler (hb₁.prod hb₂) from
    haux (S₁.dim + S₂.dim) rfl hFK₁ hFK₂
  intro n
  induction n with
  | zero =>
    intro W₁ W₂ _ _ _ _ T₁ T₂ hb₁ hb₂ hdim _ _
    exact fullKahler_of_dim_zero (hb₁.prod hb₂) (by simp [hdim])
  | succ m ih =>
    intro W₁ W₂ _ _ _ _ T₁ T₂ hb₁ hb₂ hdim hT₁ hT₂
    obtain ⟨h₁, hh₁⟩ := hT₁.exists_isAmple
    obtain ⟨h₂, hh₂⟩ := hT₂.exists_isAmple
    have hKP₀ := GradedAlgebra.satisfiesKahlerPackage_prod hb₁ hb₂ (hT₁.kahler hh₁) (hT₂.kahler hh₂)
    have hamp : (T₁.prod T₂).IsAmple (prodClass h₁ h₂) := hh₁.prod hh₂
    refine fullKahler_of_star_one_nef (hb₁.prod hb₂) ?_ ⟨prodClass h₁ h₂, hamp⟩ hamp.isNef hKP₀
    intro x
    cases x with
    | inl v₁ =>
      have hpos : 1 ≤ T₁.dim := by
        have hc := T₁.card_le_dim (T₁.singleton_mem v₁)
        simpa using hc
      have hprod := ih (show (T₁.star v₁).dim + T₂.dim = m by simp; omega) (hT₁.star v₁) hT₂
      exact hprod.fanIso (prodStarInlIso T₁ T₂ v₁).symm
    | inr v₂ =>
      have hpos : 1 ≤ T₂.dim := by
        have hc := T₂.card_le_dim (T₂.singleton_mem v₂)
        simpa using hc
      have hprod := ih (show T₁.dim + (T₂.star v₂).dim = m by simp; omega) hT₁ (hT₂.star v₂)
      exact hprod.fanIso (prodStarInrIso T₁ T₂ v₂).symm


end ClosureTheorems

end SimplicialFan
