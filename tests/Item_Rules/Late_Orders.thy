(*The late pass (32.5 of CONCEPT_DESIGN_B_REASONING.md): the four orders of the rules and the
  instance give one table*)
theory Late_Orders
  imports Late_Rules_First Late_Lcg_Last Late_L2_Last Late_L3_Last
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>Late.check_parents \<^context> "Orders"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
