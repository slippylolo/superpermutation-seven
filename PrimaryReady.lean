import PrimaryMerge
import PrimaryChunk000
import PrimaryChunk008
import PrimaryChunk016
import PrimaryChunk024
import PrimaryChunk032
import PrimaryChunk040
import PrimaryChunk048
import PrimaryChunk056
import PrimaryChunk064
import PrimaryChunk072
import PrimaryChunk080
import PrimaryChunk088
import PrimaryChunk096
import PrimaryChunk104
import PrimaryChunk112
import PrimaryChunk120
import PrimaryChunk128
import PrimaryChunk136
import PrimaryChunk144
import PrimaryChunk152
import PrimaryChunk160
import PrimaryChunk168
import PrimaryChunk176
import PrimaryChunk184
namespace Seven.Forest.Primary
theorem established : Ready 0 35348 :=
  (joinReady (joinReady (joinReady (joinReady (groupReady checks000) (joinReady (groupReady checks008) (groupReady checks016))) (joinReady (groupReady checks024) (joinReady (groupReady checks032) (groupReady checks040)))) (joinReady (joinReady (groupReady checks048) (joinReady (groupReady checks056) (groupReady checks064))) (joinReady (groupReady checks072) (joinReady (groupReady checks080) (groupReady checks088))))) (joinReady (joinReady (joinReady (groupReady checks096) (joinReady (groupReady checks104) (groupReady checks112))) (joinReady (groupReady checks120) (joinReady (groupReady checks128) (groupReady checks136)))) (joinReady (joinReady (groupReady checks144) (joinReady (groupReady checks152) (groupReady checks160))) (joinReady (groupReady checks168) (joinReady (groupReady checks176) (groupReady checks184))))))

theorem ready (n : Nat) (h : n<35348) : Witness n := established n (Nat.zero_le _) h
end Seven.Forest.Primary
