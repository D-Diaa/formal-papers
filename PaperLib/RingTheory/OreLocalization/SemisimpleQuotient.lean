module

public import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie
public import PaperLib.RingTheory.Semisimple.CentralIdempotent
public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Module.Equiv.Length

/-!
# Semisimple Artinian Quotient Rings, Uniform Dimension, and Minimal Primes

This module develops the uniform-dimension, composition-length, two-sided ideal block-splitting,
and minimal-prime decomposition theory of semisimple Artinian quotient rings and semiprime left
Goldie rings:

1. **Essential invariance, scalar restriction, and semisimple length**: `Module.uniformDim` is
   invariant under essential submodules, monotone under scalar restriction and subrings, bounded
   above by `Module.length`, and equal to `Module.length` on semisimple modules and rings.
2. **Left Ore localizations and localized left ideals**: left Ore localization at $R^0$ preserves
   the uniform dimension of every left ideal $L \le {}_R R$ and of $R$ itself, identifying the
   uniform dimension of left ideals in semiprime left Goldie rings with lengths in
   `GoldieQuotient R`.
3. **Two-sided ideal splitting and Wedderburn blocks**: surjective-pullback and product length
   additivity, the complemented splitting $Q \simeq+* (Q \⧸ K^{\complement}) \times (Q \⧸ K)$,
   and the Wedderburn–Artin decomposition into a finite product of simple Artinian rings.
4. **Minimal primes of semiprime left Goldie rings**: essentiality and regular elements in nonzero
   two-sided ideals of prime left Goldie rings, coordinate-kernel localization to each simple
   Artinian block, the finite pairwise-incomparable minimal-prime decomposition of any semiprime
   left Goldie ring, and its subring contraction companion.
5. **Concrete examples**: exact length and left uniform dimension computations on
   $\mathbb{Q} \times \mathbb{Q}$ and $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `TauCeti.IsEssential.uniformDim_eq`, `Module.uniformDim_le_restrictScalars`,
  `Subring.uniformDim_le`, `Module.uniformDim_le_length`,
  `IsSemisimpleModule.uniformDim_eq_length`, `IsSemisimpleRing.leftUniformDim_eq_length`,
  `IsSemisimpleRing.leftUniformDim_lt_top`
- `OreLocalization.IsLeftOreLocalization.uniformDim_span_image_eq`,
  `OreLocalization.IsLeftOreLocalization.leftUniformDim_eq`, `GoldieQuotient.leftUniformDim_eq`,
  `IsSemiprimeRing.leftUniformDim_eq_length_goldieQuotient`,
  `IsSemiprimeRing.leftUniformDim_eq_goldieQuotient`, `IsSemiprimeRing.leftUniformDim_lt_top`,
  `IsSemiprimeRing.uniformDim_eq_length_span_goldieQuotient`
- `Module.length_compHom_eq_of_surjective`, `Module.length_prod_self`,
  `TwoSidedIdeal.length_self_eq_add_quotient`,
  `TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing`,
  `TwoSidedIdeal.snd_ringEquivProdQuotientOfIsSemisimpleRing`,
  `TwoSidedIdeal.length_quotient_complOfIsSemisimple_eq`,
  `TwoSidedIdeal.length_self_eq_add_quotient_of_isSemisimpleRing`,
  `IsSemisimpleRing.exists_ringEquiv_pi_simpleArtinian`
- `IsPrimeRing.isEssential_asIdeal_of_ne_bot`, `IsPrimeRing.exists_mem_nonZeroDivisors_of_ne_bot`,
  `TwoSidedIdeal.kerLiftRingHom`, `OreLocalization.IsLeftOreLocalization.comp_ringEquiv`,
  `OreLocalization.IsLeftOreLocalization.iInf_ker_eval_eq_bot`,
  `OreLocalization.IsLeftOreLocalization.mk_mem_nonZeroDivisors_ker_eval`,
  `OreLocalization.IsLeftOreLocalization.isLeftOreLocalization_kerLift_eval`,
  `OreLocalization.IsLeftOreLocalization.isPrime_ker_eval`,
  `OreLocalization.IsLeftOreLocalization.isPrime_and_isLeftGoldie_quot_ker_eval`,
  `OreLocalization.IsLeftOreLocalization.eq_of_ker_eval_le`,
  `OreLocalization.IsLeftOreLocalization.exists_ker_eval_le_of_isPrime`,
  `IsSemiprimeRing.exists_finite_prime_quotient_decomposition`,
  `OreLocalization.IsLeftOreLocalization.comap_ker_eval_minimal_primes`
- `Module.length_rat_prod_rat`, `Ring.leftUniformDim_rat_prod_rat`,
  `Ring.leftUniformDim_int_prod_int`
-/

public section

open scoped BigOperators nonZeroDivisors

universe u

/-! ### 1. Uniform Dimension under Essential Submodules, Scalar Restriction, and Length -/

section UniformDimEssentialAndRestrict

private lemma iSupIndep_comap_of_injective {R₁ R₂ M₁ M₂ ι : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] {σ : R₁ →+* R₂}
    {f : M₁ →ₛₗ[σ] M₂} (hf : Function.Injective f) {U : ι → Submodule R₂ M₂} (hU : iSupIndep U) :
    iSupIndep (fun i ↦ (U i).comap f) := by
  rw [iSupIndep_def]; intro i; rw [disjoint_iff, eq_bot_iff]
  intro x ⟨hx_i, hx_sup⟩
  have hle : (⨆ (j : ι) (_ : j ≠ i), (U j).comap f) ≤ (⨆ (j : ι) (_ : j ≠ i), U j).comap f :=
    iSup₂_le fun j hj ↦ Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ U j) j hj)
  have hmem : f x ∈ U i ⊓ (⨆ (j : ι) (_ : j ≠ i), U j) := ⟨hx_i, hle hx_sup⟩
  rw [disjoint_iff.mp (hU i), Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot R₁).mpr (hf (hmem.trans (map_zero f).symm))

/-- An essential submodule $E \le M$ has the same Goldie uniform dimension as $M$:
$\mathrm{udim}_R(E) = \mathrm{udim}_R(M)$. -/
theorem TauCeti.IsEssential.uniformDim_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {E : Submodule R M} (hE : TauCeti.IsEssential E) :
    Module.uniformDim R E = Module.uniformDim R M := by
  refine le_antisymm E.uniformDim_le ((Module.uniformDim_le_iff _).mpr fun n hn ↦ ?_)
  refine Module.le_uniformDim_of_hasIndependentSubmodulesOfCard ?_
  rcases Module.hasIndependentSubmodulesOfCard_iff.mp hn with ⟨U, hU_ne, hU_ind⟩
  refine Module.hasIndependentSubmodulesOfCard_iff.mpr
    ⟨fun i ↦ (U i).comap E.subtype, fun i hbot ↦ hU_ne i ?_,
      iSupIndep_comap_of_injective E.injective_subtype hU_ind⟩
  refine (TauCeti.isEssential_iff.mp hE) (U i) ?_
  rw [eq_bot_iff]; intro x ⟨hxE, hxU⟩
  have hmem : (⟨x, hxE⟩ : E) ∈ (⊥ : Submodule R E) := hbot ▸ hxU
  exact (Submodule.mem_bot R).mpr (congr_arg Subtype.val ((Submodule.mem_bot R).mp hmem))

/-- Restricting scalars from $R$ to $S$ along a scalar tower `IsScalarTower S R M` can only
increase Goldie uniform dimension: $\mathrm{udim}_R(M) \le \mathrm{udim}_S(M)$. -/
theorem Module.uniformDim_le_restrictScalars {S R M : Type*} [Semiring S] [Semiring R]
    [AddCommMonoid M] [Module S M] [Module R M] [SMul S R] [IsScalarTower S R M] :
    Module.uniformDim R M ≤ Module.uniformDim S M := by
  refine (Module.uniformDim_le_iff _).mpr fun n hn ↦ ?_
  refine Module.le_uniformDim_of_hasIndependentSubmodulesOfCard ?_
  rcases Module.hasIndependentSubmodulesOfCard_iff.mp hn with ⟨U, hU_ne, hU_ind⟩
  refine Module.hasIndependentSubmodulesOfCard_iff.mpr
    ⟨fun i ↦ (U i).restrictScalars S,
      fun i hbot ↦ hU_ne i ((Submodule.restrictScalars_eq_bot_iff S R M).mp hbot), ?_⟩
  rw [iSupIndep_def]; intro i; rw [disjoint_iff, eq_bot_iff]
  intro x ⟨hx_i, hx_sup⟩
  have hle : (⨆ (j : Fin n) (_ : j ≠ i), (U j).restrictScalars S) ≤
      (⨆ (j : Fin n) (_ : j ≠ i), U j).restrictScalars S :=
    iSup₂_le fun j hj _ hy ↦ le_iSup₂ (f := fun j (_ : j ≠ i) ↦ U j) j hj hy
  have hmem : x ∈ U i ⊓ (⨆ (j : Fin n) (_ : j ≠ i), U j) := ⟨hx_i, hle hx_sup⟩
  rw [disjoint_iff.mp (hU_ind i), Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot S).mpr hmem

end UniformDimEssentialAndRestrict

section UniformDimSubringAndLength

/-- Subring specialization of scalar restriction for Goldie uniform dimension: for any subring
$R' \le R$ and left $R$-module $M$, $\mathrm{udim}_R(M) \le \mathrm{udim}_{R'}(M)$. -/
theorem Subring.uniformDim_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (R' : Subring R) :
    Module.uniformDim R M ≤ Module.uniformDim R' M :=
  Module.uniformDim_le_restrictScalars (S := R') (R := R) (M := M)

/-- The Goldie uniform dimension of any left $R$-module over a ring $R$ is bounded above by its
composition length: $\mathrm{udim}_R(M) \le \mathrm{length}_R(M)$. -/
theorem Module.uniformDim_le_length {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    Module.uniformDim R M ≤ Module.length R M := by
  refine (Module.uniformDim_le_iff _).mpr fun n hn ↦ ?_
  rcases Module.hasIndependentSubmodulesOfCard_iff.mp hn with ⟨U, hU_ne, hU_ind⟩
  let p : LTSeries (Submodule R M) :=
    { length := n
      toFun := fun k ↦ ⨆ (i : Fin n) (_ : i.1 < k.1), U i
      step := fun k ↦ by
        change (⨆ (i : Fin n) (_ : i.1 < k.1), U i) < ⨆ (i : Fin n) (_ : i.1 < k.succ.1), U i
        refine lt_of_le_of_ne
          (iSup₂_mono' fun i hi ↦ ⟨i, Nat.lt_succ_of_lt hi, le_rfl⟩) fun heq ↦ hU_ne k ?_
        have hk_le : U k ≤ ⨆ (i : Fin n) (_ : i.1 < k.1), U i := by
          have hk1 : U k ≤ ⨆ (i : Fin n) (_ : i.1 < k.succ.1), U i :=
            le_iSup₂ (f := fun (i : Fin n) (_ : i.1 < k.succ.1) ↦ U i) k (Nat.lt_succ_self k.1)
          exact hk1.trans heq.symm.le
        have hlt_le : (⨆ (i : Fin n) (_ : i.1 < k.1), U i) ≤
            ⨆ (i : Fin n) (_ : i ≠ k), U i :=
          iSup₂_le fun i hi ↦
            le_iSup₂ (f := fun (i : Fin n) (_ : i ≠ k) ↦ U i) i (Fin.ne_of_val_ne (Nat.ne_of_lt hi))
        exact disjoint_self.mp ((hU_ind k).mono_right (hk_le.trans hlt_le)) }
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ (Module.length R M : WithBot ℕ∞) := by
    rw [Module.coe_length]
    exact Order.LTSeries.length_le_krullDim p
  exact WithBot.coe_le_coe.mp hle

private lemma hasIndependentSubmodulesOfCard_of_le_length_isSemisimple
    {Q : Type*} [Ring Q] :
    ∀ (n : ℕ) (M : Type _) [AddCommGroup M] [Module Q M] [IsSemisimpleModule Q M],
      (n : ℕ∞) ≤ Module.length Q M → Module.HasIndependentSubmodulesOfCard Q M n
  | 0, M, _, _, _, _ => Module.HasIndependentSubmodulesOfCard.zero Q M
  | n + 1, M, _, _, _, hlen => by
    have hpos : 0 < Module.length Q M := lt_of_lt_of_le (by simp) hlen
    have : Nontrivial M := Module.length_pos_iff.mp hpos
    obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule Q M
    obtain ⟨K, hSK⟩ := exists_isCompl S
    have hlenM : Module.length Q M = 1 + Module.length Q K := by
      have hexact := Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype
        S.mkQ_surjective (LinearMap.exact_subtype_mkQ S)
      rw [hexact, Module.length_eq_one Q S, (S.quotientEquivOfIsCompl K hSK).length_eq]
    have hlenK : (n : ℕ∞) ≤ Module.length Q K := by
      rw [hlenM, Nat.cast_add, Nat.cast_one, add_comm (n : ℕ∞) 1] at hlen
      exact (WithTop.add_le_add_iff_left ENat.one_ne_top).mp hlen
    obtain ⟨V, hV_ne, hV_ind⟩ := Module.hasIndependentSubmodulesOfCard_iff.mp
      (hasIndependentSubmodulesOfCard_of_le_length_isSemisimple n K hlenK)
    let W : Fin n → Submodule Q M := fun i ↦ (V i).map K.subtype
    have hW_le : ∀ i, W i ≤ K := fun i ↦ Submodule.map_subtype_le K (V i)
    have hW_ne : ∀ i, W i ≠ ⊥ := fun i hbot ↦ hV_ne i <| by
      rw [eq_bot_iff]; intro x hx
      have hfx : (x : M) ∈ (⊥ : Submodule Q M) := hbot ▸ Submodule.mem_map_of_mem hx
      exact (Submodule.mem_bot Q).mpr (Subtype.ext ((Submodule.mem_bot Q).mp hfx))
    have hW_ind : iSupIndep W := LinearMap.iSupIndep_map K.subtype K.injective_subtype hV_ind
    refine Module.hasIndependentSubmodulesOfCard_iff.mpr ⟨Fin.cons S W, ?_, ?_⟩
    · refine Fin.cases ?_ hW_ne
      exact (isSimpleModule_iff_isAtom.mp hS).1
    · rw [iSupIndep_def]
      refine Fin.cases ?_ (fun k ↦ ?_)
      · refine hSK.disjoint.mono_right (iSup₂_le fun j hj ↦ ?_)
        refine Fin.cases (fun h ↦ (h rfl).elim) (fun m _ ↦ hW_le m) j hj
      · rw [Fin.cons_succ, disjoint_iff, eq_bot_iff]
        intro x ⟨hxWk, hxSup⟩
        let A : Submodule Q M := ⨆ (m : Fin n) (_ : m ≠ k), W m
        have hA_le : A ≤ K := iSup₂_le fun m _ ↦ hW_le m
        have hsup_le : (⨆ (j : Fin (n + 1)) (_ : j ≠ k.succ), Fin.cons S W j) ≤ S ⊔ A := by
          refine iSup₂_le fun j hj ↦ ?_
          refine Fin.cases (fun _ ↦ le_sup_left) (fun m hm ↦ ?_) j hj
          have hmk : m ≠ k := fun h ↦ hm (congr_arg Fin.succ h)
          exact (le_iSup₂ (f := fun m (_ : m ≠ k) ↦ W m) m hmk).trans le_sup_right
        rcases Submodule.mem_sup.mp (hsup_le hxSup) with ⟨s, hsS, a, haA, rfl⟩
        have hsK : s ∈ K := by
          have hsub : (s + a) - a ∈ K := K.sub_mem (hW_le k hxWk) (hA_le haA)
          rwa [add_sub_cancel_right] at hsub
        have hs0 : s = 0 := (Submodule.mem_bot Q).mp (hSK.inf_eq_bot ▸ ⟨hsS, hsK⟩)
        subst hs0; rw [zero_add] at hxWk ⊢
        exact (disjoint_iff.mp (hW_ind k)) ▸ ⟨hxWk, haA⟩

/-- On every semisimple module $M$ over a ring $Q$, Goldie uniform dimension coincides with
composition length: $\mathrm{udim}_Q(M) = \mathrm{length}_Q(M)$. -/
theorem IsSemisimpleModule.uniformDim_eq_length {Q M : Type*} [Ring Q] [AddCommGroup M]
    [Module Q M] [IsSemisimpleModule Q M] :
    Module.uniformDim Q M = Module.length Q M := by
  refine le_antisymm Module.uniformDim_le_length ?_
  by_cases htop : Module.length Q M = ⊤
  · rw [htop]
    exact top_le_iff.mpr (ENat.eq_top_iff_forall_ge.mpr fun n ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        (hasIndependentSubmodulesOfCard_of_le_length_isSemisimple n M (by rw [htop]; exact le_top)))
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    exact Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
      (hasIndependentSubmodulesOfCard_of_le_length_isSemisimple k M hk.le)

/-- For any semisimple ring $Q$, its left uniform dimension equals its left composition length:
$\mathrm{ludim}(Q) = \mathrm{length}_Q(Q)$. -/
theorem IsSemisimpleRing.leftUniformDim_eq_length {Q : Type*} [Ring Q] [IsSemisimpleRing Q] :
    Ring.leftUniformDim Q = Module.length Q Q :=
  IsSemisimpleModule.uniformDim_eq_length

/-- Every semisimple ring $Q$ has finite left uniform dimension ($\mathrm{ludim}(Q) < \top$). -/
theorem IsSemisimpleRing.leftUniformDim_lt_top {Q : Type*} [Ring Q] [IsSemisimpleRing Q] :
    Ring.leftUniformDim Q < ⊤ := by
  rw [IsSemisimpleRing.leftUniformDim_eq_length]
  exact (Module.length_ne_top (R := Q) (M := Q)).lt_top

end UniformDimSubringAndLength

/-! ### 2. Uniform Dimension of Left Ore Localizations and Localized Left Ideals -/

section OreLocalizationUniformDim

private lemma exists_sum_finset_of_mem_biSup {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (U : ι → Submodule R M) {z : M}
    (hz : z ∈ ⨆ i ∈ s, U i) :
    ∃ v : ι → M, (∀ i ∈ s, v i ∈ U i) ∧ z = ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hz
    exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hz]⟩
  | @insert a s ha ih =>
    have hsup : (⨆ i ∈ insert a s, U i) = U a ⊔ ⨆ i ∈ s, U i := by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
        (sup_le (le_iSup₂ (f := fun i (_ : i ∈ insert a s) ↦ U i) a (Finset.mem_insert_self a s))
          (iSup₂_le fun i hi ↦
            le_iSup₂ (f := fun i (_ : i ∈ insert a s) ↦ U i) i (Finset.mem_insert_of_mem hi)))
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_sup_left
      · exact (le_iSup₂ (f := fun i (_ : i ∈ s) ↦ U i) i his).trans le_sup_right
    rw [hsup, Submodule.mem_sup] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := ih hy
    refine ⟨fun i ↦ if i = a then x else v i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hx
      · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [hia] using hv i his
    · rw [Finset.sum_insert ha, ite_eq_left rfl]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hia]

/-- For a left Ore localization $h : R \to Q$ at $R^0$ and any left ideal $L \le {}_R R$, the
extended left ideal $Q \cdot h(L)$ has the same Goldie uniform dimension over $Q$ as $L$ over $R$:
$\mathrm{udim}_Q(Q \cdot h(L)) = \mathrm{udim}_R(L)$. -/
theorem OreLocalization.IsLeftOreLocalization.uniformDim_span_image_eq {R Q : Type*} [Ring R]
    [Ring Q] {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization R⁰ h) (L : Submodule R R) :
    Module.uniformDim Q (Submodule.span Q (h '' (L : Set R))) = Module.uniformDim R L := by
  let W : Submodule Q Q := Submodule.span Q (h '' (L : Set R))
  let ιL : L →ₛₗ[h] W :=
    { toFun := fun x ↦ ⟨h x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add h x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_mul h r x.1) }
  have hιL_inj : Function.Injective ιL := fun x y hxy ↦
    Subtype.ext (hh.injective (congr_arg Subtype.val hxy))
  refine le_antisymm ((Module.uniformDim_le_iff _).mpr fun n hn ↦ ?_)
    ((Module.uniformDim_le_iff _).mpr fun n hn ↦ ?_)
  · refine Module.le_uniformDim_of_hasIndependentSubmodulesOfCard ?_
    rcases Module.hasIndependentSubmodulesOfCard_iff.mp hn with ⟨V, hV_ne, hV_ind⟩
    refine Module.hasIndependentSubmodulesOfCard_iff.mpr
      ⟨fun i ↦ (V i).comap ιL, fun i hbot ↦ hV_ne i ?_,
        iSupIndep_comap_of_injective hιL_inj hV_ind⟩
    dsimp only at hbot
    rw [eq_bot_iff]; intro w hwV
    obtain ⟨s, u, huL, hsw⟩ := hh.exists_mul_mem_of_mem_span_image L w.2
    have hmem : (⟨u, huL⟩ : L) ∈ (V i).comap ιL := by
      change ιL ⟨u, huL⟩ ∈ V i
      have heq : ιL ⟨u, huL⟩ = h s • w := Subtype.ext hsw.symm
      rw [heq]
      exact (V i).smul_mem (h s) hwV
    rw [hbot, Submodule.mem_bot] at hmem
    have hu0 : u = 0 := congr_arg Subtype.val hmem
    rw [hu0, map_zero] at hsw
    exact (Submodule.mem_bot Q).mpr (Subtype.ext ((hh.isUnit s).mul_right_eq_zero.mp hsw))
  · refine Module.le_uniformDim_of_hasIndependentSubmodulesOfCard ?_
    rcases Module.hasIndependentSubmodulesOfCard_iff.mp hn with ⟨U, hU_ne, hU_ind⟩
    let U' : Fin n → Submodule R R := fun i ↦ (U i).map L.subtype
    have hU'_le : ∀ i, U' i ≤ L := fun i ↦ Submodule.map_subtype_le L (U i)
    have hU'_ne : ∀ i, U' i ≠ ⊥ := fun i hbot ↦ hU_ne i <| by
      rw [eq_bot_iff]; intro x hx
      have hfx : (x : R) ∈ (⊥ : Submodule R R) := hbot ▸ Submodule.mem_map_of_mem hx
      exact (Submodule.mem_bot R).mpr (Subtype.ext ((Submodule.mem_bot R).mp hfx))
    have hU'_ind : iSupIndep U' := LinearMap.iSupIndep_map L.subtype L.injective_subtype hU_ind
    let V' : Fin n → Submodule Q Q := fun i ↦ Submodule.span Q (h '' (U' i : Set R))
    have hV'_le : ∀ i, V' i ≤ W := fun i ↦ Submodule.span_mono (Set.image_mono (hU'_le i))
    have hV'_ind : iSupIndep V' := by
      rw [iSupIndep_def]; intro i; rw [disjoint_iff, eq_bot_iff]
      intro q ⟨hq_i, hq_sup⟩
      obtain ⟨s₀, u₀, hu₀, hsu₀⟩ := hh.exists_mul_mem_of_mem_span_image (U' i) hq_i
      have hsup_eq : (⨆ (j : Fin n) (_ : j ≠ i), V' j) =
          ⨆ j ∈ (Finset.univ.erase i), V' j := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
        · exact le_iSup₂ (f := fun j (_ : j ∈ Finset.univ.erase i) ↦ V' j) j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        · exact le_iSup₂ (f := fun j (_ : j ≠ i) ↦ V' j) j (Finset.ne_of_mem_erase hj)
      obtain ⟨v, hv, hqv⟩ := exists_sum_finset_of_mem_biSup (Finset.univ.erase i) V'
        (hsup_eq ▸ hq_sup)
      choose sv uv huv hsv using fun (j : Fin n) (hj : j ≠ i) ↦
        hh.exists_mul_mem_of_mem_span_image (U' j)
          (hv j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      let den : Fin n → Q := fun j ↦
        if hj : j = i then ↑(hh.unitMonoidHom s₀)⁻¹ else ↑(hh.unitMonoidHom (sv j hj))⁻¹
      obtain ⟨s, c, hc⟩ := hh.exists_common_left_denom den
      have hci : h (c i) * h s₀ = h s := by
        have hi := hc i; simp only [den, ↓reduceDIte] at hi
        rw [← hi, ← hh.coe_unitMonoidHom s₀, mul_assoc, Units.inv_mul, mul_one]
      have hcu₀ : h (c i • u₀) = h s * q := by
        rw [smul_eq_mul, map_mul, ← hsu₀, ← mul_assoc, hci]
      have hcsum : h (∑ j ∈ Finset.univ.erase i,
          if hj : j = i then (0 : R) else c j • uv j hj) = h s * q := by
        rw [hqv, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [hji, ↓reduceDIte]
        have hcj : h (c j) * h (sv j hji) = h s := by
          have hjc := hc j; simp only [den, hji, ↓reduceDIte] at hjc
          rw [← hjc, ← hh.coe_unitMonoidHom (sv j hji), mul_assoc, Units.inv_mul, mul_one]
        rw [smul_eq_mul, map_mul, ← hsv j hji, ← mul_assoc, hcj]
      have heq_R := hh.injective (hcu₀.trans hcsum.symm)
      have hmem_inf : c i • u₀ ∈ U' i ⊓ (⨆ (j : Fin n) (_ : j ≠ i), U' j) := by
        refine ⟨(U' i).smul_mem _ hu₀, heq_R ▸ Submodule.sum_mem _ fun j hj ↦ ?_⟩
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [hji, ↓reduceDIte]
        exact (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ U' j) j hji) ((U' j).smul_mem _ (huv j hji))
      have h0 : c i • u₀ = 0 := (Submodule.mem_bot R).mp (disjoint_iff.mp (hU'_ind i) ▸ hmem_inf)
      exact (Submodule.mem_bot Q).mpr
        ((hh.isUnit s).mul_right_eq_zero.mp (by rw [← hcu₀, h0, map_zero]))
    refine Module.hasIndependentSubmodulesOfCard_iff.mpr
      ⟨fun i ↦ (V' i).comap W.subtype, fun i hbot ↦ hU'_ne i ?_,
        iSupIndep_comap_of_injective W.injective_subtype hV'_ind⟩
    dsimp only at hbot
    rw [eq_bot_iff]; intro u hu
    have huV : h u ∈ V' i := Submodule.subset_span ⟨u, hu, rfl⟩
    have hmem : (⟨h u, hV'_le i huV⟩ : W) ∈ (⊥ : Submodule Q W) := hbot ▸ huV
    have hhu0 : h u = 0 := congr_arg Subtype.val ((Submodule.mem_bot Q).mp hmem)
    exact (Submodule.mem_bot R).mpr (hh.injective (hhu0.trans (map_zero h).symm))

/-- Any left Ore localization $h : R \to Q$ at $R^0$ preserves left Goldie uniform dimension:
$\mathrm{ludim}(Q) = \mathrm{ludim}(R)$. -/
theorem OreLocalization.IsLeftOreLocalization.leftUniformDim_eq {R Q : Type*} [Ring R] [Ring Q]
    {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization R⁰ h) :
    Ring.leftUniformDim Q = Ring.leftUniformDim R := by
  have hspan : Submodule.span Q (h '' ((⊤ : Submodule R R) : Set R)) = ⊤ := by
    refine top_unique fun q _ ↦ ?_
    have h1 : (1 : Q) ∈ Submodule.span Q (h '' ((⊤ : Submodule R R) : Set R)) :=
      Submodule.subset_span ⟨1, Submodule.mem_top, map_one h⟩
    simpa [smul_eq_mul] using Submodule.smul_mem _ q h1
  have h1 := hh.uniformDim_span_image_eq ⊤
  rw [hspan] at h1
  rw [Ring.leftUniformDim_def, Ring.leftUniformDim_def,
    ← (Submodule.topEquiv (R := Q) (M := Q)).uniformDim_eq,
    ← (Submodule.topEquiv (R := R) (M := R)).uniformDim_eq]
  exact h1

/-- For any ring $R$ with `[OreLocalization.OreSet R⁰]`, the classical left quotient ring
`GoldieQuotient R` has the same left uniform dimension as $R$. -/
theorem GoldieQuotient.leftUniformDim_eq {R : Type*} [Ring R] [OreLocalization.OreSet R⁰] :
    Ring.leftUniformDim (GoldieQuotient R) = Ring.leftUniformDim R :=
  GoldieQuotient.isLeftOreLocalization_numeratorRingHom.leftUniformDim_eq

/-- For any semiprime left Goldie ring $R$ equipped with `[OreLocalization.OreSet R⁰]`, the left
uniform dimension of $R$ equals the left composition length of `GoldieQuotient R`. -/
theorem IsSemiprimeRing.leftUniformDim_eq_length_goldieQuotient {R : Type*} [Ring R]
    [OreLocalization.OreSet R⁰] (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    Ring.leftUniformDim R = Module.length (GoldieQuotient R) (GoldieQuotient R) := by
  have : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  rw [← GoldieQuotient.leftUniformDim_eq (R := R), IsSemisimpleRing.leftUniformDim_eq_length]

/-- For any semiprime left Goldie ring $R$ equipped with `[OreLocalization.OreSet R⁰]`, the left
uniform dimension of $R$ coincides with the left uniform dimension of `GoldieQuotient R`. -/
theorem IsSemiprimeRing.leftUniformDim_eq_goldieQuotient {R : Type*} [Ring R]
    [OreLocalization.OreSet R⁰] (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    Ring.leftUniformDim R = Ring.leftUniformDim (GoldieQuotient R) := by
  have : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  rw [hsp.leftUniformDim_eq_length_goldieQuotient hG, IsSemisimpleRing.leftUniformDim_eq_length]

/-- Every semiprime left Goldie ring $R$ has finite left uniform dimension
($\mathrm{ludim}(R) < \top$). -/
theorem IsSemiprimeRing.leftUniformDim_lt_top {R : Type*} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    Ring.leftUniformDim R < ⊤ := by
  let _ : OreLocalization.OreSet R⁰ := hsp.oreSetLeftGoldie hG
  have : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  rw [← GoldieQuotient.leftUniformDim_eq (R := R)]
  exact IsSemisimpleRing.leftUniformDim_lt_top

/-- For a semiprime left Goldie ring $R$ equipped with `[OreLocalization.OreSet R⁰]` and any left
ideal $L \le {}_R R$, $\mathrm{udim}_R(L)$ equals the composition length of the extended left ideal
$\mathrm{GoldieQuotient}(R) \cdot \iota(L)$ over `GoldieQuotient R`. -/
theorem IsSemiprimeRing.uniformDim_eq_length_span_goldieQuotient {R : Type*} [Ring R]
    [OreLocalization.OreSet R⁰] (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R)
    (L : Submodule R R) :
    Module.uniformDim R L =
      Module.length (GoldieQuotient R)
        (Submodule.span (GoldieQuotient R)
          ((OreLocalization.numeratorRingHom (S := R⁰) : R →+* GoldieQuotient R) ''
            (L : Set R))) := by
  have : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  rw [← GoldieQuotient.isLeftOreLocalization_numeratorRingHom.uniformDim_span_image_eq L,
    IsSemisimpleModule.uniformDim_eq_length]

end OreLocalizationUniformDim

/-! ### 3. Two-Sided Ideal Splitting, Length Additivity, and Wedderburn Blocks -/

section LengthAndSemisimpleSplitting

/-- Pulling back scalar multiplication along a surjective ring homomorphism $f : R \to+* S$
preserves module composition length. -/
theorem Module.length_compHom_eq_of_surjective {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module S M] (f : R →+* S) (hf : Function.Surjective f) :
    @Module.length R M _ _ (Module.compHom M f) = Module.length S M := by
  let _ : Module R M := Module.compHom M f
  have : RingHomSurjective f := ⟨hf⟩
  let l : M →ₛₗ[f] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso
    (Submodule.orderIsoMapComapOfBijective l Function.bijective_id)

/-- Left composition length is additive on direct products of rings:
$\mathrm{length}_{A \times B}(A \times B) = \mathrm{length}_A(A) + \mathrm{length}_B(B)$. -/
theorem Module.length_prod_self (A B : Type*) [Ring A] [Ring B] :
    Module.length (A × B) (A × B) = Module.length A A + Module.length B B := by
  let mA : Module (A × B) A := Module.compHom A (RingHom.fst A B)
  let mB : Module (A × B) B := Module.compHom B (RingHom.snd A B)
  let f : @LinearMap (A × B) (A × B) _ _ (RingHom.id _) A (A × B) _ _ mA _ :=
    { toFun := fun a ↦ (a, 0), map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r _ ↦ Prod.ext rfl (mul_zero r.2).symm }
  let g : @LinearMap (A × B) (A × B) _ _ (RingHom.id _) (A × B) B _ _ _ mB :=
    { toFun := Prod.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hexact : Function.Exact f g := fun p ↦
    ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, by rintro ⟨a, rfl⟩; rfl⟩
  have hadd := @Module.length_eq_add_of_exact (A × B) (A × B) _ _ _ A B _ _ mA mB f g
    (fun _ _ h ↦ congr_arg Prod.fst h) (fun b ↦ ⟨(0, b), rfl⟩) hexact
  rw [hadd,
    Module.length_compHom_eq_of_surjective (M := A) (RingHom.fst A B) Prod.fst_surjective,
    Module.length_compHom_eq_of_surjective (M := B) (RingHom.snd A B) Prod.snd_surjective]

/-- For any ring $Q$ and any two-sided ideal $K$ of $Q$, the left composition length of $Q$ splits
additively as $\mathrm{length}_Q(Q) = \mathrm{length}_{Q/K}(Q/K) + \mathrm{length}_Q(K)$. -/
theorem TwoSidedIdeal.length_self_eq_add_quotient {Q : Type*} [Ring Q] (K : TwoSidedIdeal Q) :
    Module.length Q Q = Module.length (Q ⧸ K) (Q ⧸ K) + Module.length Q K.asIdeal := by
  let π : Q →+* Q ⧸ K := TwoSidedIdeal.Quotient.mkRingHom K
  have hπ_surj : Function.Surjective π := by
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]; exact TwoSidedIdeal.Quotient.mk_surjective K
  let mQ : Module Q (Q ⧸ K) := Module.compHom (Q ⧸ K) π
  let g : @LinearMap Q Q _ _ (RingHom.id _) Q (Q ⧸ K) _ _ _ mQ :=
    { toFun := π, map_add' := map_add π, map_smul' := fun r x ↦ map_mul π r x }
  have hexact : Function.Exact K.asIdeal.subtype g := fun x ↦ by
    change π x = 0 ↔ x ∈ Set.range K.asIdeal.subtype
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hadd := @Module.length_eq_add_of_exact Q Q _ _ _ K.asIdeal (Q ⧸ K) _ _ _ mQ
    K.asIdeal.subtype g K.asIdeal.injective_subtype hπ_surj hexact
  rw [hadd, Module.length_compHom_eq_of_surjective (M := Q ⧸ K) π hπ_surj, add_comm]

/-- In a semisimple ring $Q$, the canonical ring isomorphism
$Q \simeq+* (Q \⧸ K^{\complement}) \times (Q \⧸ K)$ putting $Q \⧸ K$ in the second factor. -/
@[expose]
noncomputable def TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] (K : TwoSidedIdeal Q) :
    Q ≃+* (Q ⧸ K.complOfIsSemisimple) × (Q ⧸ K) :=
  K.ringEquivQuotientProdCompl.trans RingEquiv.prodComm

/-- Definitional unfolding of `TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing`. -/
theorem TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing_def {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] (K : TwoSidedIdeal Q) :
    K.ringEquivProdQuotientOfIsSemisimpleRing =
      K.ringEquivQuotientProdCompl.trans RingEquiv.prodComm :=
  rfl

/-- Evaluation of `TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing` at $q \in Q$. -/
@[simp, grind =]
theorem TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing_apply {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] (K : TwoSidedIdeal Q) (q : Q) :
    K.ringEquivProdQuotientOfIsSemisimpleRing q =
      (TwoSidedIdeal.Quotient.mk K.complOfIsSemisimple q, TwoSidedIdeal.Quotient.mk K q) := by
  rw [TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing_def, RingEquiv.trans_apply,
    K.ringEquivQuotientProdCompl_apply]
  rfl

/-- The second projection of `TwoSidedIdeal.ringEquivProdQuotientOfIsSemisimpleRing K` is the
canonical quotient homomorphism `TwoSidedIdeal.Quotient.mkRingHom K`. -/
@[simp]
theorem TwoSidedIdeal.snd_ringEquivProdQuotientOfIsSemisimpleRing {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] (K : TwoSidedIdeal Q) :
    (RingHom.snd (Q ⧸ K.complOfIsSemisimple) (Q ⧸ K)).comp
        (K.ringEquivProdQuotientOfIsSemisimpleRing :
          Q →+* (Q ⧸ K.complOfIsSemisimple) × (Q ⧸ K)) =
      TwoSidedIdeal.Quotient.mkRingHom K := by
  ext q; simp

/-- In a semisimple ring $Q$, the left composition length of the complementary quotient
$Q \⧸ K^{\complement}$ equals the left composition length of $K$ as a left ideal of $Q$. -/
theorem TwoSidedIdeal.length_quotient_complOfIsSemisimple_eq {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] (K : TwoSidedIdeal Q) :
    Module.length (Q ⧸ K.complOfIsSemisimple) (Q ⧸ K.complOfIsSemisimple) =
      Module.length Q K.asIdeal := by
  let π : Q →+* Q ⧸ K.complOfIsSemisimple := TwoSidedIdeal.Quotient.mkRingHom K.complOfIsSemisimple
  have hπ_surj : Function.Surjective π := by
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
    exact TwoSidedIdeal.Quotient.mk_surjective K.complOfIsSemisimple
  let _ : Module Q (Q ⧸ K.complOfIsSemisimple) := Module.compHom (Q ⧸ K.complOfIsSemisimple) π
  let f : K.asIdeal →ₗ[Q] Q ⧸ K.complOfIsSemisimple :=
    { toFun := fun x ↦ π x.1, map_add' := fun x y ↦ map_add π x.1 y.1
      map_smul' := fun r x ↦ map_mul π r x.1 }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp ?_), fun q ↦ ?_⟩
    · have hsub : x.1 - y.1 ∈ K.complOfIsSemisimple := by
        rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact (map_sub π x.1 y.1).trans (sub_eq_zero.mpr hxy)
      exact (TwoSidedIdeal.mem_bot Q).mp (K.inf_complOfIsSemisimple ▸ ⟨K.sub_mem x.2 y.2, hsub⟩)
    · obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective K.complOfIsSemisimple q
      have ha : a ∈ K ⊔ K.complOfIsSemisimple := K.sup_complOfIsSemisimple ▸ TwoSidedIdeal.mem_top Q
      rcases TwoSidedIdeal.mem_sup.mp ha with ⟨k, hk, c, hc, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      change π k = TwoSidedIdeal.Quotient.mk K.complOfIsSemisimple (k + c)
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom, map_add,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hc, add_zero]
  rw [← Module.length_compHom_eq_of_surjective (M := Q ⧸ K.complOfIsSemisimple) π hπ_surj]
  exact (LinearEquiv.ofBijective f hbij).length_eq.symm

/-- In a semisimple ring $Q$, the left composition length splits across any two-sided ideal $K$
as $\mathrm{length}_Q(Q) = \mathrm{length}_{Q/K}(Q/K) + \mathrm{length}_Q(K)$. -/
theorem TwoSidedIdeal.length_self_eq_add_quotient_of_isSemisimpleRing {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] (K : TwoSidedIdeal Q) :
    Module.length Q Q = Module.length (Q ⧸ K) (Q ⧸ K) + Module.length Q K.asIdeal := by
  rw [K.ringEquivProdQuotientOfIsSemisimpleRing.length_self_eq,
    Module.length_prod_self, K.length_quotient_complOfIsSemisimple_eq, add_comm]

/-- **Wedderburn–Artin Simple-Artinian Block Decomposition.** Every semisimple ring $Q$ is
ring-isomorphic to a finite direct product $\prod_{i < s} B_i$ of simple Artinian rings. -/
theorem IsSemisimpleRing.exists_ringEquiv_pi_simpleArtinian (Q : Type u) [Ring Q]
    [IsSemisimpleRing Q] :
    ∃ (s : ℕ) (B : Fin s → Type u) (_ : ∀ i, Ring (B i))
      (_ : ∀ i, IsSimpleRing (B i)) (_ : ∀ i, IsArtinianRing (B i)),
      Nonempty (Q ≃+* ∀ i, B i) := by
  obtain ⟨s, D, d, hD, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing Q
  refine ⟨s, fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i),
    fun i ↦ by let _ : DivisionRing (D i) := hD i; infer_instance,
    fun i ↦ by let _ : DivisionRing (D i) := hD i; have : NeZero (d i) := hd i; infer_instance,
    fun i ↦ by let _ : DivisionRing (D i) := hD i; infer_instance,
    ⟨e⟩⟩

end LengthAndSemisimpleSplitting

/-! ### 4. Essential Ideals in Prime Rings and Minimal Primes of Semiprime Goldie Rings -/

section PrimeAndMinimalPrimes

/-- Every nonzero two-sided ideal of a prime ring is essential as a left ideal. -/
theorem IsPrimeRing.isEssential_asIdeal_of_ne_bot {R : Type*} [Ring R] (hp : IsPrimeRing R)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : TauCeti.IsEssential I.asIdeal := by
  rw [TauCeti.isEssential_iff]; intro L hIL; by_contra hL
  have hIa_ne : I.asIdeal ≠ ⊥ := fun h0 ↦ hI (TwoSidedIdeal.asIdeal_injective h0)
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I.asIdeal).mp hIa_ne
  obtain ⟨b, hbL, hb0⟩ := (Submodule.ne_bot_iff L).mp hL
  have harb : ∀ r : R, a * r * b = 0 := fun r ↦ (Submodule.mem_bot R).mp <| hIL ▸
    ⟨TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right _ b (I.mul_mem_right a r haI)),
      L.smul_mem (a * r) hbL⟩
  exact (hp.eq_zero_or_eq_zero harb).elim ha0 hb0

/-- Every nonzero two-sided ideal of a prime left Goldie ring contains a regular element
$c \in R^0$. -/
theorem IsPrimeRing.exists_mem_nonZeroDivisors_of_ne_bot {R : Type*} [Ring R]
    (hp : IsPrimeRing R) (hG : IsLeftGoldieRing R) {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ∈ R⁰ := by
  have : IsPrimeRing R := hp
  simpa only [TwoSidedIdeal.mem_asIdeal] using
    ((IsPrimeRing.toIsSemiprimeRing (R := R)).isEssential_iff_exists_mem_nonZeroDivisors hG).mp
      (hp.isEssential_asIdeal_of_ne_bot hI)

/-- Unital first-isomorphism descent of a ring homomorphism $f : A \to+* B$ to an injective unital
ring homomorphism $A \⧸ \ker f \to+* B$. -/
@[expose]
def TwoSidedIdeal.kerLiftRingHom {A B : Type*} [Ring A] [Ring B] (f : A →+* B) :
    A ⧸ TwoSidedIdeal.ker f →+* B where
  toFun := TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom
    (fun _ hx ↦ (TwoSidedIdeal.mem_ker f).mp hx)
  map_one' := by
    rw [← TwoSidedIdeal.Quotient.mk_one (TwoSidedIdeal.ker f), TwoSidedIdeal.Quotient.lift_mk]
    exact map_one f
  map_mul' := map_mul (TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom _)
  map_zero' := map_zero (TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom _)
  map_add' := map_add (TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom _)

/-- Definitional underlying function of `TwoSidedIdeal.kerLiftRingHom`. -/
theorem TwoSidedIdeal.kerLiftRingHom_def {A B : Type*} [Ring A] [Ring B] (f : A →+* B) :
    (TwoSidedIdeal.kerLiftRingHom f : A ⧸ TwoSidedIdeal.ker f → B) =
      TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.toNonUnitalRingHom
        (fun _ hx ↦ (TwoSidedIdeal.mem_ker f).mp hx) :=
  rfl

/-- Evaluating `TwoSidedIdeal.kerLiftRingHom f` on a quotient class `Quotient.mk (ker f) a`
recovers $f(a)$. -/
@[simp, grind =]
theorem TwoSidedIdeal.kerLiftRingHom_mk {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (a : A) :
    TwoSidedIdeal.kerLiftRingHom f (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) = f a :=
  TwoSidedIdeal.Quotient.lift_mk (TwoSidedIdeal.ker f) f.toNonUnitalRingHom _ a

/-- The descended unital ring homomorphism `TwoSidedIdeal.kerLiftRingHom f` is injective. -/
theorem TwoSidedIdeal.kerLiftRingHom_injective {A B : Type*} [Ring A] [Ring B] (f : A →+* B) :
    Function.Injective (TwoSidedIdeal.kerLiftRingHom f) :=
  TwoSidedIdeal.Quotient.lift_injective_of_ker_le _ fun _ hx ↦ hx

/-- Postcomposing a left Ore localization $h : R \to+* Q$ with a ring equivalence
$e : Q \simeq+* Q'$ yields a left Ore localization $e \circ h : R \to+* Q'$. -/
theorem OreLocalization.IsLeftOreLocalization.comp_ringEquiv {R Q Q' : Type*} [Ring R] [Ring Q]
    [Ring Q'] {S : Submonoid R} {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization S h)
    (e : Q ≃+* Q') :
    OreLocalization.IsLeftOreLocalization S (e.toRingHom.comp h) := by
  refine ⟨e.injective.comp hh.injective, fun s ↦ (hh.isUnit s).map e.toRingHom, fun q' ↦ ?_⟩
  obtain ⟨a, s, hsq⟩ := hh.exists_mul_eq (e.symm q')
  have hmapped := congr_arg e hsq; simp only [map_mul, RingEquiv.apply_symm_apply] at hmapped
  exact ⟨a, s, hmapped⟩

private lemma isUnit_of_mul_right_eq_zero_imp_of_isArtinianRing {B : Type*} [Ring B]
    [IsArtinianRing B] {b : B} (hb : ∀ x : B, x * b = 0 → x = 0) : IsUnit b := by
  let f : Module.End B B := LinearMap.mulRight B b
  have hf_inj : Function.Injective f := fun x y hxy ↦
    sub_eq_zero.mp (hb (x - y) (by simpa [f, sub_mul] using sub_eq_zero.mpr hxy))
  have hpow_inj : ∀ k : ℕ, Function.Injective (f ^ k : Module.End B B) := fun k ↦ by
    induction k with
    | zero => exact Function.injective_id
    | succ k ih => rw [pow_succ]; exact ih.comp hf_inj
  let chain : ℕ →o (Submodule B B)ᵒᵈ :=
    { toFun := fun k ↦ OrderDual.toDual (LinearMap.range (f ^ k : Module.End B B))
      monotone' := fun k m hkm ↦ by
        change LinearMap.range (f ^ m : Module.End B B) ≤ LinearMap.range (f ^ k : Module.End B B)
        rintro _ ⟨x, rfl⟩
        exact ⟨(f ^ (m - k) : Module.End B B) x, by
          rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le hkm]⟩ }
  obtain ⟨m, hm⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp
    (inferInstance : IsArtinian B B)) chain
  have hstab : LinearMap.range (f ^ m : Module.End B B) =
      LinearMap.range (f ^ (m + 1) : Module.End B B) :=
    congr_arg OrderDual.ofDual (hm (m + 1) (Nat.le_succ m))
  rcases (hstab ▸ ⟨1, rfl⟩ : (f ^ m : Module.End B B) 1 ∈
      LinearMap.range (f ^ (m + 1) : Module.End B B)) with ⟨z, hz⟩
  have hfz : f z = 1 := hpow_inj m (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hz)
  have hzb : z * b = 1 := hfz
  have hbz : b * z = 1 := sub_eq_zero.mp (hb (b * z - 1) (by
    rw [sub_mul, one_mul, mul_assoc, hzb, mul_one, sub_self]))
  exact ⟨⟨b, z, hbz, hzb⟩, rfl⟩

private lemma exists_le_of_iInf_fin_le_isPrime {R : Type*} [Ring R] {A : TwoSidedIdeal R}
    (hA : A.IsPrime) :
    ∀ {s : ℕ} (I : Fin s → TwoSidedIdeal R), (⨅ i : Fin s, I i) ≤ A → ∃ i : Fin s, I i ≤ A
  | 0, _, hle => False.elim (hA.ne_top (top_unique (by simpa only [iInf_of_empty] using hle)))
  | s + 1, I, hle => by
    have hsplit : (⨅ i : Fin (s + 1), I i) = I 0 ⊓ ⨅ j : Fin s, I j.succ :=
      le_antisymm (le_inf (iInf_le I 0) (le_iInf fun j ↦ iInf_le I j.succ))
        (le_iInf (Fin.cases inf_le_left fun j ↦ inf_le_right.trans (iInf_le _ j)))
    rw [hsplit] at hle
    rcases hA.le_or_le_of_inf_le hle with h0 | htail
    · exact ⟨0, h0⟩
    · obtain ⟨j, hj⟩ := exists_le_of_iInf_fin_le_isPrime hA (fun j ↦ I j.succ) htail
      exact ⟨j.succ, hj⟩

section BlockComponents

variable {R : Type*} [Ring R] {s : ℕ} {B : Fin s → Type*} [∀ i, Ring (B i)]
  {h : R →+* ∀ i, B i}

/-- In a left Ore localization $h : R \to+* \prod_{i < s} B_i$ at $R^0$, the coordinate kernels
$P_i = \ker(\mathrm{ev}_i \circ h)$ intersect trivially: $\bigcap_{i < s} P_i = \bot$. -/
theorem OreLocalization.IsLeftOreLocalization.iInf_ker_eval_eq_bot
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) :
    (⨅ i : Fin s, TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) = ⊥ := by
  ext r
  simp only [TwoSidedIdeal.mem_iInf, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_ker,
    RingHom.comp_apply, Pi.evalRingHom_apply]
  exact ⟨fun hall ↦ hh.injective (by rw [map_zero]; exact funext hall),
    fun hr i ↦ by rw [hr, map_zero, Pi.zero_apply]⟩

/-- Under a left Ore localization $h : R \to+* \prod_{i < s} B_i$ at $R^0$, every regular element
$c \in R^0$ maps to a regular element in each quotient $R \⧸ \ker(\mathrm{ev}_i \circ h)$. -/
theorem OreLocalization.IsLeftOreLocalization.mk_mem_nonZeroDivisors_ker_eval
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) (i : Fin s) {c : R} (hc : c ∈ R⁰) :
    TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) c ∈
      (R ⧸ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h))⁰ := by
  let π := (Pi.evalRingHom B i).comp h
  have hu : IsUnit (TwoSidedIdeal.kerLiftRingHom π
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker π) c)) := by
    rw [TwoSidedIdeal.kerLiftRingHom_mk]; exact (hh.isUnit ⟨c, hc⟩).map (Pi.evalRingHom B i)
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx ↦ TwoSidedIdeal.kerLiftRingHom_injective π ?_,
    fun x hx ↦ TwoSidedIdeal.kerLiftRingHom_injective π ?_⟩
  · rw [map_zero]; exact hu.mul_right_eq_zero.mp (by rw [← map_mul, hx, map_zero])
  · rw [map_zero]; exact hu.mul_left_eq_zero.mp (by rw [← map_mul, hx, map_zero])

/-- When each factor $B_i$ is left Artinian, the descended coordinate embedding
$R \⧸ \ker(\mathrm{ev}_i \circ h) \to+* B_i$ of a left Ore localization $h : R \to+* \prod_i B_i$
at $R^0$ is itself a left Ore localization at $(R \⧸ \ker(\mathrm{ev}_i \circ h))^0$. -/
theorem OreLocalization.IsLeftOreLocalization.isLeftOreLocalization_kerLift_eval
    [∀ i, IsArtinianRing (B i)] (hh : OreLocalization.IsLeftOreLocalization R⁰ h) (i : Fin s) :
    OreLocalization.IsLeftOreLocalization
      (R ⧸ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h))⁰
      (TwoSidedIdeal.kerLiftRingHom ((Pi.evalRingHom B i).comp h)) := by
  let π := (Pi.evalRingHom B i).comp h
  let P := TwoSidedIdeal.ker π
  let φ := TwoSidedIdeal.kerLiftRingHom π
  refine ⟨TwoSidedIdeal.kerLiftRingHom_injective π, fun u ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨d, hd⟩ := TwoSidedIdeal.Quotient.mk_surjective P u.1
    refine isUnit_of_mul_right_eq_zero_imp_of_isArtinianRing fun x hx ↦ ?_
    let w : ∀ j : Fin s, B j := Function.update 0 i x
    obtain ⟨a, t, htw⟩ := hh.exists_mul_eq w
    have hti : h t i * x = h a i := by
      have hi := congr_fun htw i
      simpa only [w, Pi.mul_apply, Function.update_self] using hi
    have had_mem : a * d ∈ P := by
      rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply, map_mul, Pi.mul_apply,
        ← hti, mul_assoc]
      have hφu : φ u.1 = h d i := by rw [← hd, TwoSidedIdeal.kerLiftRingHom_mk]; rfl
      rw [← hφu, hx, mul_zero]
    have ha_mul : TwoSidedIdeal.Quotient.mk P a * u.1 = 0 := by
      rw [← hd, ← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact had_mem
    have ha0 : TwoSidedIdeal.Quotient.mk P a = 0 := (mem_nonZeroDivisors_iff.mp u.2).2 _ ha_mul
    have hai0 : h a i = 0 :=
      (TwoSidedIdeal.mem_ker π).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ha0)
    have ht_unit : IsUnit (h t i) := (hh.isUnit t).map (Pi.evalRingHom B i)
    exact ht_unit.mul_right_eq_zero.mp (hti.trans hai0)
  · let w : ∀ j : Fin s, B j := Function.update 0 i b
    obtain ⟨a, t, htw⟩ := hh.exists_mul_eq w
    refine ⟨TwoSidedIdeal.Quotient.mk P a,
      ⟨TwoSidedIdeal.Quotient.mk P t, hh.mk_mem_nonZeroDivisors_ker_eval i t.2⟩, ?_⟩
    rw [TwoSidedIdeal.kerLiftRingHom_mk, TwoSidedIdeal.kerLiftRingHom_mk]
    have hi := congr_fun htw i
    simpa only [w, π, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.mul_apply,
      Function.update_self] using hi

/-- When each factor $B_i$ is simple Artinian, each coordinate quotient
$R \⧸ \ker(\mathrm{ev}_i \circ h)$ is a prime left Goldie ring. -/
theorem OreLocalization.IsLeftOreLocalization.isPrime_and_isLeftGoldie_quot_ker_eval
    [∀ i, IsSimpleRing (B i)] [∀ i, IsArtinianRing (B i)]
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) (i : Fin s) :
    IsPrimeRing (R ⧸ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) ∧
      IsLeftGoldieRing (R ⧸ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) :=
  isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization
    (hh.isLeftOreLocalization_kerLift_eval i)

/-- When each factor $B_i$ is simple Artinian, each coordinate kernel
$\ker(\mathrm{ev}_i \circ h)$ is a prime two-sided ideal of $R$. -/
theorem OreLocalization.IsLeftOreLocalization.isPrime_ker_eval
    [∀ i, IsSimpleRing (B i)] [∀ i, IsArtinianRing (B i)]
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) (i : Fin s) :
    (TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)).IsPrime :=
  TwoSidedIdeal.isPrime_iff_isPrimeRing_quotient.mpr
    (hh.isPrime_and_isLeftGoldie_quot_ker_eval i).1

/-- When each factor $B_i$ is nontrivial (in particular simple), the coordinate kernels
$\ker(\mathrm{ev}_i \circ h)$ of a left Ore localization $h : R \to+* \prod_i B_i$ are pairwise
incomparable. -/
theorem OreLocalization.IsLeftOreLocalization.eq_of_ker_eval_le [∀ i, Nontrivial (B i)]
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) {i j : Fin s}
    (hle : TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h) ≤
      TwoSidedIdeal.ker ((Pi.evalRingHom B j).comp h)) :
    i = j := by
  by_contra hij
  let w : ∀ k : Fin s, B k := Function.update 0 j (1 : B j)
  obtain ⟨a, t, htw⟩ := hh.exists_mul_eq w
  have ha_i : a ∈ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h) := by
    rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply]
    have hi := congr_fun htw i
    simp only [w, Pi.mul_apply, Function.update_of_ne hij, Pi.zero_apply, mul_zero] at hi
    exact hi.symm
  have ha_j : h a j = 0 := (TwoSidedIdeal.mem_ker _).mp (hle ha_i)
  have ht_j : h t j = 0 := by
    have hj := congr_fun htw j
    simpa only [w, Pi.mul_apply, Function.update_self, mul_one, ha_j] using hj
  have ht_unit : IsUnit (h t j) := (hh.isUnit t).map (Pi.evalRingHom B j)
  rw [ht_j] at ht_unit
  exact not_isUnit_zero ht_unit

/-- Every prime two-sided ideal $A$ of $R$ contains at least one coordinate kernel
$\ker(\mathrm{ev}_i \circ h)$ of a left Ore localization $h : R \to+* \prod_i B_i$ at $R^0$. -/
theorem OreLocalization.IsLeftOreLocalization.exists_ker_eval_le_of_isPrime
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) {A : TwoSidedIdeal R} (hA : A.IsPrime) :
    ∃ i : Fin s, TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h) ≤ A :=
  exists_le_of_iInf_fin_le_isPrime hA _ (hh.iInf_ker_eval_eq_bot.trans_le bot_le)

/-- Subring pullback of minimal primes: if $R' \le R$ is a subring whose restriction
$h|_{R'} : R' \to+* \prod_i B_i$ is a left Ore localization at $(R')^0$, then the contractions
$P'_i = P_i \cap R'$ of $P_i = \ker(\mathrm{ev}_i \circ h)$ are pairwise incomparable prime
two-sided ideals of $R'$ with trivial intersection that contain every minimal prime of $R'$. -/
theorem OreLocalization.IsLeftOreLocalization.comap_ker_eval_minimal_primes
    [∀ i, IsSimpleRing (B i)] [∀ i, IsArtinianRing (B i)]
    {R' : Subring R}
    (hh' : OreLocalization.IsLeftOreLocalization (R'⁰) (h.comp R'.subtype))
    {P : Fin s → TwoSidedIdeal R}
    (hP : ∀ i, P i = TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) :
    (⨅ i : Fin s, (P i).comap R'.subtype) = ⊥ ∧
      (∀ i, ((P i).comap R'.subtype).IsPrime) ∧
      (∀ i j : Fin s, (P i).comap R'.subtype ≤ (P j).comap R'.subtype → i = j) ∧
      (∀ A : TwoSidedIdeal R', A.IsPrime → ∃ i : Fin s, (P i).comap R'.subtype ≤ A) := by
  have hcomap : ∀ i : Fin s,
      (P i).comap R'.subtype = TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp (h.comp R'.subtype)) :=
    fun i ↦ by rw [hP i]; ext x; simp [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_ker]
  simp_rw [hcomap]
  exact ⟨hh'.iInf_ker_eval_eq_bot, fun i ↦ hh'.isPrime_ker_eval i,
    fun _ _ hle ↦ hh'.eq_of_ker_eval_le hle, fun _ hA ↦ hh'.exists_ker_eval_le_of_isPrime hA⟩

end BlockComponents

/-- **Minimal Prime Decomposition of Semiprime Left Goldie Rings.** Every semiprime left Goldie
ring $R$ admits a left Ore localization $h : R \to+* \prod_{i < s} B_i$ into a finite product of
simple Artinian rings whose coordinate kernels $P_i = \ker(\mathrm{ev}_i \circ h)$ form a finite
pairwise incomparable family of prime ideals with $\bigcap_i P_i = \bot$, every prime ideal of $R$
contains some $P_i$, each $R \⧸ P_i$ is a prime left Goldie ring with left Ore localization
$R \⧸ P_i \to+* B_i$, and every $c \in R^0$ remains regular modulo each $P_i$. -/
theorem IsSemiprimeRing.exists_finite_prime_quotient_decomposition {R : Type u} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    ∃ (s : ℕ) (B : Fin s → Type u) (_ : ∀ i, Ring (B i))
      (_ : ∀ i, IsSimpleRing (B i)) (_ : ∀ i, IsArtinianRing (B i))
      (h : R →+* ∀ i, B i) (P : Fin s → TwoSidedIdeal R),
      OreLocalization.IsLeftOreLocalization R⁰ h ∧
      (∀ i, P i = TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)) ∧
      (⨅ i : Fin s, P i) = ⊥ ∧
      (∀ i, (P i).IsPrime) ∧
      (∀ i, ∃ φ : R ⧸ P i →+* B i,
        (∀ r, φ (TwoSidedIdeal.Quotient.mk (P i) r) = h r i) ∧
        OreLocalization.IsLeftOreLocalization (R ⧸ P i)⁰ φ) ∧
      (∀ i, IsPrimeRing (R ⧸ P i) ∧ IsLeftGoldieRing (R ⧸ P i)) ∧
      (∀ (i : Fin s) {c : R}, c ∈ R⁰ → TwoSidedIdeal.Quotient.mk (P i) c ∈ (R ⧸ P i)⁰) ∧
      (∀ i j : Fin s, P i ≤ P j → i = j) ∧
      (∀ A : TwoSidedIdeal R, A.IsPrime → ∃ i : Fin s, P i ≤ A) := by
  let _ : OreLocalization.OreSet R⁰ := hsp.oreSetLeftGoldie hG
  have _ : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  obtain ⟨s, B, hRing, hSimp, hArt, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_simpleArtinian (GoldieQuotient R)
  let h : R →+* ∀ i, B i := e.toRingHom.comp OreLocalization.numeratorRingHom
  have hh : OreLocalization.IsLeftOreLocalization R⁰ h :=
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom.comp_ringEquiv e
  let P : Fin s → TwoSidedIdeal R := fun i ↦ TwoSidedIdeal.ker ((Pi.evalRingHom B i).comp h)
  refine ⟨s, B, hRing, hSimp, hArt, h, P, hh, fun _ ↦ rfl, hh.iInf_ker_eval_eq_bot,
    fun i ↦ hh.isPrime_ker_eval i,
    fun i ↦ ⟨TwoSidedIdeal.kerLiftRingHom ((Pi.evalRingHom B i).comp h),
      fun r ↦ TwoSidedIdeal.kerLiftRingHom_mk _ r, hh.isLeftOreLocalization_kerLift_eval i⟩,
    fun i ↦ hh.isPrime_and_isLeftGoldie_quot_ker_eval i,
    fun i _ hc ↦ hh.mk_mem_nonZeroDivisors_ker_eval i hc,
    fun _ _ hle ↦ hh.eq_of_ker_eval_le hle,
    fun _ hA ↦ hh.exists_ker_eval_le_of_isPrime hA⟩

end PrimeAndMinimalPrimes

/-! ### 5. Concrete Examples -/

section Witnesses

/-- The left composition length of $\mathbb{Q} \times \mathbb{Q}$ is $2$. -/
theorem Module.length_rat_prod_rat : Module.length (ℚ × ℚ) (ℚ × ℚ) = 2 := by
  rw [Module.length_prod_self ℚ ℚ, Module.length_eq_one ℚ ℚ]
  norm_num

/-- The left uniform dimension of the semisimple ring $\mathbb{Q} \times \mathbb{Q}$ is $2$. -/
theorem Ring.leftUniformDim_rat_prod_rat : Ring.leftUniformDim (ℚ × ℚ) = 2 := by
  rw [IsSemisimpleRing.leftUniformDim_eq_length, Module.length_rat_prod_rat]

/-- The left uniform dimension of the semiprime left Goldie ring $\mathbb{Z} \times \mathbb{Z}$
is $2$. -/
theorem Ring.leftUniformDim_int_prod_int : Ring.leftUniformDim (ℤ × ℤ) = 2 := by
  let h : ℤ × ℤ →+* ℚ × ℚ :=
    RingHom.prod ((Int.castRingHom ℚ).comp (RingHom.fst ℤ ℤ))
      ((Int.castRingHom ℚ).comp (RingHom.snd ℤ ℤ))
  have hh : OreLocalization.IsLeftOreLocalization (ℤ × ℤ)⁰ h := by
    refine ⟨fun x y hxy ↦ Prod.ext (Int.cast_injective (congr_arg Prod.fst hxy))
      (Int.cast_injective (congr_arg Prod.snd hxy)), fun s ↦ ?_, fun q ↦ ?_⟩
    · have hs1 : s.1.1 ≠ 0 := fun h0 ↦ by
        have hmul : ((1 : ℤ), (0 : ℤ)) * s.1 = 0 := Prod.ext (by simp [h0]) (by simp)
        have h10 := (mem_nonZeroDivisors_iff.mp s.2).2 (1, 0) hmul
        exact one_ne_zero (congr_arg Prod.fst h10)
      have hs2 : s.1.2 ≠ 0 := fun h0 ↦ by
        have hmul : ((0 : ℤ), (1 : ℤ)) * s.1 = 0 := Prod.ext (by simp) (by simp [h0])
        have h01 := (mem_nonZeroDivisors_iff.mp s.2).2 (0, 1) hmul
        exact one_ne_zero (congr_arg Prod.snd h01)
      rcases (Int.cast_ne_zero (α := ℚ).mpr hs1).isUnit with ⟨u1, hu1⟩
      rcases (Int.cast_ne_zero (α := ℚ).mpr hs2).isUnit with ⟨u2, hu2⟩
      exact ⟨⟨(u1, u2), (↑u1⁻¹, ↑u2⁻¹), Prod.ext u1.mul_inv u2.mul_inv,
        Prod.ext u1.inv_mul u2.inv_mul⟩, Prod.ext hu1 hu2⟩
    · have hd1 : ((q.1.den : ℤ)) ≠ 0 := Int.natCast_ne_zero.mpr q.1.den_nz
      have hd2 : ((q.2.den : ℤ)) ≠ 0 := Int.natCast_ne_zero.mpr q.2.den_nz
      have hs_mem : ((q.1.den : ℤ), (q.2.den : ℤ)) ∈ (ℤ × ℤ)⁰ := by
        rw [mem_nonZeroDivisors_iff]
        refine ⟨fun x hx ↦ Prod.ext (mul_eq_zero.mp (congr_arg Prod.fst hx) |>.resolve_left hd1)
          (mul_eq_zero.mp (congr_arg Prod.snd hx) |>.resolve_left hd2),
          fun x hx ↦ Prod.ext (mul_eq_zero.mp (congr_arg Prod.fst hx) |>.resolve_right hd1)
            (mul_eq_zero.mp (congr_arg Prod.snd hx) |>.resolve_right hd2)⟩
      refine ⟨(q.1.num, q.2.num), ⟨((q.1.den : ℤ), (q.2.den : ℤ)), hs_mem⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · change ((q.1.den : ℤ) : ℚ) * q.1 = (q.1.num : ℚ)
        rw [Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
      · change ((q.2.den : ℤ) : ℚ) * q.2 = (q.2.num : ℚ)
        rw [Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  rw [← hh.leftUniformDim_eq, Ring.leftUniformDim_rat_prod_rat]

end Witnesses
