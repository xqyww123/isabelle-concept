theory Table_Merge_A2
  imports Table_Merge_Base
begin

text \<open>The second import in the block of hm, in a later theory; the first in the block of hn.\<close>

import_concept (in hm) hmq

import_concept (in hn) hnp

end
