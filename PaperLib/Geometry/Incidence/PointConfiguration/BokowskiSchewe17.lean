module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic

import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M1
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M2
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M3
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17M4
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S01
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S02
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S03
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S04
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S05
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S06
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S07
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S08
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S09
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S10
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S11
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S12
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S13
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S14
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S15
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S16
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S17
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S18
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S19
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S20
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S21
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S22
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S23
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S24
import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17S25

/-!
# Nonexistence of Real Geometric `(17_4)` Configurations

This module combines the verified three-stage Bokowski–Schewe classification and refutation
pipeline for `(17_4)` configurations (`M = 13`, `E = 4`):
1. the `1270`-entry catalog `cat17` (`1253` mod-2 Grassmann–Plücker certificates and `17`
   algebraic projective-coordinate refutations),
2. the Stage-1 canonical `E`-type enumeration (`11` isomorphism classes),
3. the witnessed Stage-2 `M`-tuple enumeration (`2054` canonical patterns), and
4. the Stage-3 leaf-witnessed backtrack refutation (`39147` leaves across `25` shards).

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

namespace PaperLib.PointConfiguration

open scoped LinearAlgebra.Projectivization

public section

private theorem refEType17_1 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T1) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_1 hg hem
  exact ref17_S01_t1 d' hem' hpm_mem hg'

private theorem refEType17_2 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T2) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_2 hg hem
  rw [mem_canonMs17T2_iff] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S01_t2 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S02_t2 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S03_t2 d' hem' h hg'
  exact ref17_S04_t2 d' hem' hpm_mem hg'

private theorem refEType17_3 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T3) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_3 hg hem
  rw [mem_canonMs17T3_iff] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S04_t3 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S05_t3 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S06_t3 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S07_t3 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S08_t3 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S09_t3 d' hem' h hg'
  exact ref17_S10_t3 d' hem' hpm_mem hg'

private theorem refEType17_4 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T4) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_4 hg hem
  rw [← List.take_append_drop 75 canonMs17T4, List.mem_append] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S10_t4 d' hem' h hg'
  rw [← List.take_append_drop 79 (canonMs17T4.drop 75), List.mem_append, List.drop_drop] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S11_t4 d' hem' h hg'
  exact ref17_S12_t4 d' hem' hpm_mem hg'

private theorem refEType17_5 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T5) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_5 hg hem
  rw [← List.take_append_drop 6 canonMs17T5, List.mem_append] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S12_t5 d' hem' h hg'
  exact ref17_S13_t5 d' hem' hpm_mem hg'

private theorem refEType17_6 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T6) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_6 hg hem
  rw [← List.take_append_drop 31 canonMs17T6, List.mem_append] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S13_t6 d' hem' h hg'
  rw [← List.take_append_drop 31 (canonMs17T6.drop 31), List.mem_append, List.drop_drop] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S14_t6 d' hem' h hg'
  change List.ofFn d'.pm ∈ canonMs17T6.drop 62 at hpm_mem
  rw [← List.take_append_drop 48 (canonMs17T6.drop 62), List.mem_append, List.drop_drop] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S15_t6 d' hem' h hg'
  change List.ofFn d'.pm ∈ canonMs17T6.drop 110 at hpm_mem
  rw [← List.take_append_drop 39 (canonMs17T6.drop 110), List.mem_append,
    List.drop_drop] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S16_t6 d' hem' h hg'
  change List.ofFn d'.pm ∈ canonMs17T6.drop 149 at hpm_mem
  rw [← List.take_append_drop 39 (canonMs17T6.drop 149), List.mem_append,
    List.drop_drop] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S17_t6 d' hem' h hg'
  exact ref17_S18_t6 d' hem' hpm_mem hg'

private theorem refEType17_7 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T7) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_7 hg hem
  exact ref17_S18_t7 d' hem' hpm_mem hg'

private theorem refEType17_8 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T8) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_8 hg hem
  rw [mem_canonMs17T8_iff] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S18_t8 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S19_t8 d' hem' h hg'
  exact ref17_S20_t8 d' hem' hpm_mem hg'

private theorem refEType17_9 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T9) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_9 hg hem
  rw [mem_canonMs17T9_iff] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S20_t9 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S21_t9 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S22_t9 d' hem' h hg'
  exact ref17_S23_t9 d' hem' hpm_mem hg'

private theorem refEType17_10 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T10) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_10 hg hem
  exact ref17_S23_t10 d' hem' hpm_mem hg'

private theorem refEType17_11 (d : Decomp 13 4)
    (hg : DecompGood (by omega) d) (hem : List.ofFn d.em = em17T11) : False := by
  obtain ⟨d', hg', hem', hpm_mem⟩ := exists_canonM17_11 hg hem
  rw [mem_canonMs17T11_iff] at hpm_mem
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S23_t11 d' hem' h hg'
  rcases hpm_mem with h | hpm_mem
  · exact ref17_S24_t11 d' hem' h hg'
  exact ref17_S25_t11 d' hem' hpm_mem hg'

/-- There is no real geometric `(17_4)` point-line configuration in `ℙ ℝ (Fin 3 → ℝ)`
(Bokowski–Schewe, 2013). -/
theorem not_exists_isGeomConfig_seventeen_four_real :
    ¬ ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), Projectivization.IsGeomConfig 17 4 P L := by
  rintro ⟨P, L, hcfg⟩
  obtain ⟨inc, hc, hr⟩ := exists_combConfig_and_hasRealGeom_of_isGeomConfig hcfg
  obtain ⟨d, hg⟩ := exists_decompGood (M := 13) (E := 4) (by omega) hc hr
  obtain ⟨hlist, hh_mem, d', hg', hem'⟩ :=
    exists_canonEType (E := 4) (by omega)
      (highMasks := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]) (permsE := perms4)
      (canonHs := canonHs17) (by decide) (by decide) (by decide) checkAllETypes17 hg
  rw [mem_canonHs17_iff] at hh_mem
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_1 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_2 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_3 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_4 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_5 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_6 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_7 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_8 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_9 d' hg' (hem'.trans (by decide))
  rcases hh_mem with rfl | hh_mem
  · exact refEType17_10 d' hg' (hem'.trans (by decide))
  subst hh_mem
  exact refEType17_11 d' hg' (hem'.trans (by decide))

end

end PaperLib.PointConfiguration
